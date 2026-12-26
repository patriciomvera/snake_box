import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 13745036271621) (leaf 84122371432581)) (.fork (leaf 110511187435657) (leaf 41232558546947)))) (.fork (.fork (leaf 41232692764675) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 112711552868493) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 96217938927759)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 18143082831885) (leaf 114910844559497))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 45631276212227) (leaf 82814444134824463330082835))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 116008879808643) (.fork (leaf 46731190509587) (leaf 15944596496389))) (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (.fork (leaf 30238247673875) (leaf 30238650343447)) (.fork (leaf 47832447000599) (leaf 30238650327059))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 47832446984211) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (.fork (leaf 87421443301523) (leaf 118208171548823)) (.fork (leaf 7896026202252887867526) (leaf 1253401)))) (.fork (.fork (leaf 48930482233367) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 101715094462601) (leaf 119307280507017))))) (.fork (.fork (.fork (leaf 119309428007063) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 50031738707987))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (leaf 6862900449933387776138))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8043492070650799079562) (.fork (leaf 8043618171440365453450) (leaf 18143888236557))) (.fork (leaf 51129505521691) (.fork (leaf 51129505521677) (leaf 85835946946058649289785356)))) (.fork (.fork (leaf 85837127663781805736280076) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 18144022454295) (leaf 34636831121435)) (.fork (leaf 17044242358287) (leaf 52228882915351))))) (.fork (.fork (.fork (leaf 105014166282395) (.fork (leaf 105014032031895) (leaf 122606218076311))) (.fork (.fork (leaf 122608365592731) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (leaf 8191210140627843104918) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (leaf 35736342749213))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 21442960056323) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 98417767637123)))) (.fork (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 55528357404677))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 125905692565667)) (.fork (leaf 125906229502117) (leaf 125906229436549))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724199971) (leaf 56628003266595))) (.fork (.fork (leaf 56628540137507) (leaf 56628540203047)) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 127005338427555) (.fork (leaf 8486322021408760414342) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 6862972516324592599178)))) (.fork (.fork (leaf 8633913990596238000266) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 59926672416811) (leaf 59926403915789)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 8707709976289488486564) (leaf 1433647)) (.fork (leaf 26941189349415) (leaf 61026184060971)))) (.fork (.fork (leaf 61026184060967) (.fork (leaf 61026049810471) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)) (.fork (leaf 97318524510375) (leaf 131403519221931))))) (.fork (.fork (.fork (leaf 131403519221927) (.fork (leaf 131404458746023) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 35737416622125))) (.fork (.fork (leaf 26941189365777) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416605713))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 97318524526737))) (.fork (leaf 132503030849709) (.fork (leaf 132503030849681) (leaf 132503030833297)))) (.fork (.fork (leaf 7084346957107568115856) (.fork (leaf 8855301943827363070096) (leaf 1466419))) (.fork (.fork (leaf 63225878470707) (leaf 63225610002467)) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133603213615283) (.fork (leaf 133602810945699) (leaf 1482805))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (leaf 136901614280857))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 94905178124557991190806554) (leaf 9224227824150620029098)))) (.fork (.fork (leaf 9224227824150620029082) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738222026797)) (.fork (leaf 35738222026781) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570745373)))) (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100905971885) (leaf 9298023808194401632412))) (.fork (.fork (leaf 1564735) (leaf 35738356244535)) (.fork (leaf 35738356244527) (leaf 35738356244511))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956091) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (.fork (leaf 69823350956087) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638576148527)))) (.fork (.fork (leaf 34638576148511) (.fork (leaf 69823216705591) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 105015911243935)) (.fork (leaf 140200551866527) (leaf 140200551768223))))) (.fork (.fork (.fork (leaf 7084410014100092207262) (.fork (leaf 9371810785588751548590) (leaf 9371810785588751548574))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228420168508112928)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 125907840344261))) (.fork (.fork (leaf 125908377215173) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 5839069255))) (.fork (.fork (leaf 6912860231) (leaf 807167736395659413314345648134)) (.fork (leaf 15503794375) (leaf 15503909063)))) (.fork (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 48933703852103)) (.fork (leaf 57730333745223) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 128107668906183) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 7181295691) (leaf 7181393995))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))) (.fork (.fork (leaf 70730204155725631133859978) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 114912724082885) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777)))) (.fork (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8855378520966094717072) (.fork (leaf 63228026200147) (leaf 63227623530515))) (.fork (.fork (leaf 63228026216531) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133605361377491)))) (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 48934106587207) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 47834326425623)))) (.fork (.fork (leaf 52232641372183) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 66526963769431))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 119311307448473) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 9150562459341049888920) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733439179) (.fork (leaf 138003542139083) (leaf 121510733373595))) (.fork (.fork (leaf 122610245001371) (leaf 138003407790235)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51133398294557) (.fork (leaf 68725718605853) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 68725718491165)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 9298154428528259072156))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424395685918) (leaf 105785658223678075989245982)))) (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612319) (.fork (leaf 140202699579551) (leaf 9371950412022486253726))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051105)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800609) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025179345))))) (.fork (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63229100073059)))) (.fork (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606435250403) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 59930430971941))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076771388835266596) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 1892455)))) (.fork (.fork (leaf 61029942616135) (.fork (leaf 57731273252903) (leaf 61029808136231))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))) (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (leaf 66528037642343)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 132506789388489) (leaf 9150666052579048063144))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 9150666052578913616040) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076801099)) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (leaf 130307900137643) (.fork (leaf 131407411765419) (leaf 129207851638955))) (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 68727060930667))))) (.fork (.fork (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 110016824881924623630630988) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597)))) (.fork (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 139104127590605))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 110621361578709332567834702) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 131407411994799))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 1974385)))) (.fork (.fork (leaf 62129856946281) (.fork (leaf 62129856946225) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 132507192107185))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)))) (.fork (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114))) (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 916112505662633731795905560626))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16309313747)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 68727329415253))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 139104933028083) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260775) (leaf 69826975260759))))) (.fork (.fork (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 2056315) (leaf 69827377979507))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 67627683373115)))) (.fork (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))) (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 139104127525053) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9445872510601273245884))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 115457101795695841518534718) (.fork (leaf 140204310257855) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))))) (.fork (.fork (.fork (leaf 9408965512754617893054) (.fork (leaf 70927023841401) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590881) (leaf 70926889590849))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089889)) (.fork (leaf 70926621089857) (leaf 70926620958785))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3326223))))) (.fork (.fork (.fork (leaf 3358995) (.fork (leaf 3227927) (leaf 3277079))) (.fork (.fork (leaf 3326231) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3391773)))) (.fork (.fork (leaf 3359011) (.fork (leaf 3309861) (leaf 3326245))) (.fork (.fork (leaf 3211559) (leaf 3227943)) (.fork (leaf 3309863) (leaf 3326247))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195179) (.fork (leaf 3244331) (leaf 3326251))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (leaf 3506477) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3440943) (leaf 3457327)) (.fork (leaf 3359031) (leaf 3408183))))) (.fork (.fork (.fork (leaf 3424567) (.fork (leaf 3506487) (leaf 3522871))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723)))) (.fork (.fork (leaf 3506491) (.fork (leaf 3522875) (leaf 3350935))) (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3490125)) (.fork (leaf 3293521) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3490139) (leaf 3211615))) (.fork (.fork (leaf 3244383) (leaf 3277151)) (.fork (leaf 3293535) (leaf 3318163)))) (.fork (.fork (leaf 3342687) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3228009) (leaf 3309929))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3195245) (leaf 3309933))) (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3260783) (leaf 3285391)))) (.fork (.fork (leaf 3309935) (.fork (leaf 3342703) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3424627)) (.fork (leaf 3539315) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3539321)) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 10200743943)) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (leaf 11543830572) (.fork (leaf 11678048302) (leaf 12214255623))) (.fork (.fork (leaf 12214919222) (leaf 14227767303)) (.fork (leaf 16107233392) (leaf 17046757502))))) (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11543863340) (leaf 11678081070)) (.fork (leaf 12214951990) (leaf 14227767307)))) (.fork (.fork (leaf 15301959780) (.fork (leaf 16107266160) (leaf 17046790270))) (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100065222246416) (.fork (leaf 123154966773776) (leaf 131951059927056))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 100065759117336)))) (.fork (.fork (leaf 10201194520) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))))) (.fork (.fork (.fork (leaf 92369580261406) (.fork (leaf 100066161770526) (leaf 123155906297886))) (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 100066832859176) (leaf 11274936360)))) (.fork (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 138549740404776) (leaf 139649252048936))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 138550008840236) (leaf 100067235512366)) (.fork (leaf 125356003328046) (leaf 131953073193006)))) (.fork (.fork (leaf 138550143057966) (.fork (leaf 12214460470) (leaf 13893025846))) (.fork (.fork (leaf 123157516910646) (leaf 125356540198966)) (.fork (leaf 131953610063926) (leaf 138550679928886))))) (.fork (.fork (.fork (leaf 139650191573046) (.fork (leaf 14227767375) (leaf 17046683727))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))) (.fork (.fork (leaf 138553766936676) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [6, 5, 15] (by decide)),(m.upC 7 1 [3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 0, 40] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 0 [8, 26, 42] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 0 [8, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩,⟨(m.upC 13 0 [12, 15, 45] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 10] (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 0 [12, 10, 6] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),⟨(m.upC 14 1 [12, 10, 30] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [16, 26, 50] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 18] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 0 [23, 18, 54] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),⟨(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 0 [30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 26, 14] (by decide)),⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [38, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [38, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩,⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [42, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 40, 34] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 60] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),⟨(m.upC 47 0 [45, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 53] (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 5 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 16 0 (by decide)),⟨(m.bitC 17 4 (by decide)),(m.bitC 17 5 (by decide))⟩⟩,⟨⟨(m.bitC 18 1 (by decide)),(m.bitC 18 2 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 2 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 4 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 4 (by decide)),⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 37 4 (by decide))⟩,⟨(m.bitC 39 4 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 44 4 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 2 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.bitC 54 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 54 5 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.bitC 56 2 (by decide))⟩,⟨(m.bitC 56 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 26 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 26 0 (by decide)),⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩,⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81367350284298,151736094461963,81369497767948,151738241945613,310099059052558,362876690927632,433245435105297,433247582588946,433251877556243,59379802542102,182525104853015,340888606314520,340889143185433,464034445496346,393666775060507,85771840229405,94567933251614,94568470122527,376077273894944,376077810765857,393671070552098,23356280867,27651444772,62015180838,62015639591,62013018152,195732667797546,195734815412267,230921334984748,459649822396461,477242008440878,477244156055601,512428528144434,512430675628083,28725186612,28725579829,398961164933269543421546551,58794086456,63089053753,55033827386,63089512507,63086891068,34536232497912903700542,239718501879871,239714204815424,459650896138305,459650894303298,486039175204931,521223547293764,521227842523205,486039173369926,521223545458759,21745864777,25503961163,29798928461,21206896719,32174977212080062009424,195736426352721,208931102888018,195736424386643,191337304133716,208930563919957,477245765029974,472846644777047,543216462696536,208932176760921,204533591281754,208931637792859,490441517404252,486042933760093,552014168559710,486042931925087,490440978436192,552013629591649,244119770468450,230925091967075,244119231500388,525629111111781,512434432610406,525628574109799,508035312357480,543222907768937,543220758188139,244120844341356,239722258862189,244120307208302,244120305373295,521231599505520,525629646016625,516831405510770,552017925083251,31947657332,33021399157,31409672310,31408623735,33021464696,31946543225,31945494650,33020809339,33020285052,33019236477,26577834110,26576785535,3664450022650534889795930886272,66311590017,67385331842,65773604995,65772556420,67385397381,66311000198,66310475911,67384742025,67384217738,60941766795,56645750924,302267762492004626020765837,274910391472270,266113224183951,266113223659664,257312835670162,556419732115603,556418657849492,556418657325205,556418656276630,538822176313495,538822175264920,279308438048921,266113761120410,266113760596123,266113759547548,279307900653725,279307900129438,279307899080863,261711418069152,261707123101857,560817241297058,560817240772771,279309511921828,274910928015525,274910927491238,274910926442663,279308974002344,279308972953769,270508584964266,270504289996971,560818852565164,556420268658861,556420268134574,556420267085999,560818315169968,560818314645681,552017925607603,552013630640308,30507002302834934255472677865918647,379611858025047785011482809,25962752060549764298613802255945915,3723878398533908715133967536317,290175846595386507745562815,33945864616760112255170,374793864665728548109258950,295012731564574974149791944,311907879299243541086212300,23909610725211147210957,4026765519,6174249168,10469216465,36780085459,38390698197,40538181847,44833149145,3490025691,4026896605,11543089375,37853958369,38390829283,41612054757,45907022055,129757137703144,120959970414825,129756063437034,129756062912747,411265941475564,398071264547053,31289353326164871090414,33650536567599693697263,394124871286943072905269488,33945864629959086248177,200133935993074,186939257491699,200134472863988,472847183614197,481643276636406,481643813507319,235322603573496,222127925072121,516831944216827,516832481087740,25962752060549764262585005237047550,229719520423821942130184448,110874169601,86178107650,220047817025446136090661123,37635807919851809476869,379619974628471217820340487,111947911433,110876397835,114094936332,29856974723800339790458176694391053,473913975381508598435877134,2535607095586705494856107430159,23041778044314926414897535674814738,2367220645020199975997378334995,2060145022143449308805405741332,116243075349,3733781910583041524623104545047,291385511383846930658562329,291386101679666085457367323,102823137565,84567363871,116242747681,113023684899,102284235044,110874038565,308311653576219430940381480,1709784646780773366659653855012440492937514,102284431659,3773395991840173693419877044524,696981374102783336584288512231770890441005,113021522222,696979375635865440794415236090395668844850,3080069778227238724361444069683,478750269027835068952154420,484784271504135513069195574,3723878398533872666537954611511,3819501137640591673,3070237586602510439716137668922,2198811231504886504404969623868,113022505277,27747218134252147839295,2535609513438380717716632736064,3783299521305122794240196153666,67797605706495997883648211980384342345,3070244840157428127491185905994,1992894264339822927009259099388007521128782,85080896402656397139494066357909393746,302266581756288517379789139,461828407236833154376339798,10304702164991478401066422056653145,111948763482,309522645611327497235796316,10304702166201142054406405964435810,37783526058004213338468,111950074213,25151356591633120091278263918104937,3783299521305122734857978089834,25151445801896717317554086385226091,4169529558678970041954773569901,114095001966,2674044785940832235261180186992,295012731672674566863458673,3723878399419406515654096589170,1881880445346907620353327534451,101211345268,46773449806549502104435078530350984275945695023481,34536232493505190302075,297430878405763610013012348,2535592586705838537842948084094,2535609513438380695726400180607,3169281252668854067275066937728,10304078169458791172989369094705537,20771713137710892578834817741558150,696981374102783336584288512231770889916808,696981373615767788967665741560503438676361,302266581756288516842918282,37192671561571062813068,25962752060549764298607202233389454,36602664210315653419408,24339961175909654795021939850645906,25475914766626949163754738743677332,25151386309447765522154602164425110,23041728504950476403144989771960728,25151356598886822673028006196384153,308312391481982579375968666,70456386216624323759461067773664432543,111946928544,115170382241,461828554846790351815905699,3783298311641415349487571767716,479948568225676996370370982,4288379048182891887777912721831,101210689960,479958604479581744309408170,70457359891139638563532955323616924077,110873776558,268405146651481279625531823,1709726168700643943845543476688374083588529,3733781910583005487027845075380,24339961175909507221069350174233013,3733781919438559667073520112055,30506011840789780536677421982454200,25475914766627096899847914417197497,696982703574227489305465605738508566008250,84567101884,114097164733,27585315141253940271372237661835711,3723878398533908688737902825922,116242878915,25475914766626949163759140548284868,3080101211478870072072065388997,25475914764209097614608468057952711,30506011840789780536677421982454216,34156776173469107190387181735416265,253892933046530587658666959617190629834,102821302731,696979375635865440794415236090395400507853,3763492480381408725488492253648,25962752021863695313052498299490769,213351479155282403686396023352931914201,3109780340941191465814249509338,3763492480381300654491941310940,30506011840789780536712618435154397,111947452894,86177649119,3179160593728676871368181158368,374776154674522877107835362,3109852885197285618142229107171,67798417171261757632956485501488140775,2476177510334501825987165655528,3723878398533818651929728487915,4080405121582948001594859852268,3793203032468739777818263032301,302259497341767517918794222,109799772655,2080014525801965717620751525415156205392369,461828554846790343225610738,37339633152170875228660,3070233959825105641224507953653,3179184781248341435964895007222,4080405121582948001594859327991,116241764856,3080149569840360739476367479289,25962752021863695313052503131984378,3070273863969513885511768936955,67797605706496000835523644320311874047]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 261233635634449359538023451917298376680802772971684157166636277645318851644192852638683975962939325399480878050002041217409181856766581702316223676979026804599685688056851162146137662134804007345715836981849162352861204380359991237447718542278873571539723577660538041502106528628298900436702796849512104360999963972129419673296459457662131825929517790153977758053957623988336785740500149033574695354875885431855837302377940889585995237649248953096719186370052750535720506680767927232146475035350457405408159649058245267523175284784356077626457174651013790015585083509323098633702815320267533786193917563882336667189484673484375194505995915244203284043381900383590746580757885054822466150526354895394680855030587520076176631784228920765523848847651571051558028796140481637592304231012574340668184156219231119635682827111388325695254718435568566129272440550131126637664286730610398320367894048635237123113695625985924928509577919310495169280736593160785382212810079617682978907865443994036389342579822750838751984696972319603975657884668444802996278836741956220508086305818107661543754451502564014374479101358504666398715477211125119337091347171010480565547554159310175494379588096680424726428639820079039731949449869862328035553394614030667063493373694226386224141511319750061524443830943423676372183811340505439191358414102004584966897494627802739652426439949233051651323365500700770067158694765660649069492576440317352469761978017672525226418698363954633996129149239417365918983000543793849829880305440011454790648446450325352095814725654899616165458842781818592541589146304029454284388167863962119405856189814602296488424491066440465068609090128853767263372319691386070284241747820794153755731349727509285563933107140252543537706444327054611506288548170724208665437318290432443222167675513902558971175170098236566578415910552533456544434250898022247383642970981942181096689330325400643999668936799621509187490911043454371520528700766372633073052433126101061318332046267603256286634914747384045737541906750351161318989775289923055488471637425325900124769344631911153476435737432860492969506687845497318754635303057135370723485330101736283133632108027874921272472853105878458200168830216722578505244100478451084495967568355209837952308597333957668986480219291642803622169205704726777151368186889987149901301505806545474889784487524025725147537029942605873179114599757583404389625758328425504082510016684339182875010553489290348336709554549852035451034976084382057767422742290104647623341811491602887431596880126856863202245689557525676082407556233334893744245113221910462925019132893224083915890793761725693900140788003636610304227901606252743869868400519927616119384539640548288097544904918635546571778924123679682409412364593423301385358913732811979423037628609614609622155185820127872365456834705221408290603029380045163336421095631944517823593847584776203176889243318246245446666472748864148248926294770156140497426657195943011799799484926103121970139399463379934467207626160070868141089195163896673154479345856917145032187483724115591834403298194330472880261040412871859187556967833076033588908481406385729964050249325355596591057334806871957841536236016397161740759393610992320340596338454786204330734140223118680630722194893660806604590047306319938180228957834922125906255521603531007737926955077851272084420946880668118446501944781276124667244144692097267964503770219135083503905527389188995367109197825316465522942283325343254243128325070813876546074366354582843588820440722320509437364241593768650294146319845296655802845251036803231088471451811486220972675323062507887258035614581937415270033135524493189835416100220642180568042518595877888248953185226347985344018494516582192852953812625443635791710955382020150868051468098234637792585895960469204835446583946409797825272622293513520670690495570431456448540724750397006145916502229282964939802612871463635624605497555644582112915732942210763337024574052242527431903119766930384153572808488815284442639699299197271933358402872756494342254060277390033113105070748922705321777218889016490397828283251070379966773374056986083052557651180057009749067506640846159208834504352329374797970107109087989836276784796955638298876481508727551279604031420635260359878297698726813564060169960329766710422224001729945800652431147175743208527274011033923070933978211943426)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [163514598081719703039442570109407990274,111949287940,3070237586159788581942008254982,3624823851101936661010415194631,696981374102783355927101626065837685215770,83086648750900355681845256572353122844,489630011036498777707057694,3723878399124258614864468775459,3783299521305122770042350178852,70456386216624325530816945786311741992,454574999821002989960434220,379620269776376397172642349,304674690433802035743035955,302267467254038449236808245,4576057476125528631,35420667275173707649593,26861378024972473799227,383168100815253521239532163320635263188547134939370045,32321614270791040504383,25962752079892577412450068075024961,3109852876342722328979213029955,37486702611429177889349,459410703171527897864081991,25962752021863695313052498836492872,85080896402675740690495679971961868874,374785156793719442012574284,2515784337298990773601278628431,2377097571032919162774279688784,308312538371269263399064145,278084522940468074709783122,30108185147923100734036,32173968282603196322389,32174472685761461817942,27451601799733551108695,27451890065298370400856,34535655962384952005209,31584104809011551474266,33945288085635041661531,360275537912893099765469788,423142632912737697581175389,442485446296811935570006622,336094069753274360757031520,442485446314837330271343201,355439244338615427194229346,355439244482730615270085219,423142632894712303955415652,423138205676134613663027813,406215605402765843581375078,1238086331854510674207962862183,1257898213499540007081870234216,3070244848864345375677988147817,1257898213499503969488221246058,1257819624170995367112986006123,30506011840789485046408510727557740,493256788495342665231176302,4278468282136083506145896501871,4248740792394188442878695838327,4248757717651027156438692467321,113023029882,105504936571,105507099260,475112864947218479671546494,475123491568991181428036224,106578023041,106578547330,106580710019,107654648452,108727407237,108727865990,489619974782594029768020616,489630601404366731524510346,109799248523,109798986380,109799707277,282920816586794549789332110,282920816586794547641848463,282920816586794543883752080,282920816586794551936815761,282920816586794546031235730,282920816586801150348759700,2317687329479273182044364214933,2317699420803900981371137692311,2515777080644479513137025127064,2377127796244516922344565117593,2317687329479093038056585040538,2317687329479020945277100757659,30255578934535570723484,34682797512225863111325,4863953572553265824,25680894517037350785699,25680894486251025207974,309522645737428285192540840,39845561740338169025194,20284796639806441709928712057918126,423138205676125801732084399,1267804147680352996499180032689,9817716331555491812103613364081332,37487062721259959587511,299847991904976554378924728,494465713594297782285439673,424348016056649290152481466,24795342688717003559615,443690829170483356947780289,278084522940468083568153282,3723878398533530386369204687555,3070237586602510439716138193604,3070237586602564485112032072389,3819512132756705992,2525695107773648276458404778697,696978712644490027189555267240234031289036,26043881732822558899625518589285069,140911798570541065353197898586057904846,3763492480381300689674971222735,3070293205897184004040505758416,3070293205454462146271476519633,155537688445777277236064237862169875155,37044413121220783444692,208703562655783283247874723706804441816,1049896470536797712518548263644,25962752021863695295038099790009053,1703608617503989227955391042273,308313128739137215874208483,3138925056327649805029766477880289047087209445185550488316,252563705030938630862968020451947221768,32764300128355721909002,3723878398533314149815147074315,696981373615767788967370575634328238166796,411048357058066173695496974,696981374102783355927101626065837685740303,2228558066273847025726294823696,2535592586705838537851002163985,229723652998950395410486036,2416745504574418062178744144661,3109856503120181183861853426454,3921925832277013384419533460248,37783490024808610927388,3109858921414632362678089487134,3724005349912121789189585638176,309522645611320897482625827,4107742508908417828,5397395639021407137048467986849182812005929767,275661947511497510402855721,309522645611320900167078699,2535592584787124932802786136876,309522645467177112707240749,15172906370813698856760166757700422,36455018197933184127816,2159214076980386613862436442955,32764840562511371801428,696982703574217583366856150860193460917077,170160494612241416774290725262301074271,11240887867063642683024572968393436269821301601,3119763651097492908273138930530,19554590255807385621907232716493669,628608254103506612568437919512816461300472569293975172124856488810,309522645467170511610942315,309522645467163914541175660,5397134272916944778554550091983957481145275245,309522645683378491520422766,3109856503562993133419739550575,193451598171349688572154737,3783299521305176813237878625138,11419370057883928557015418172918131317833732982,290166990302589735440487287,290167582453918325531743096,25714074064434744971474952225306577451899612429104711260410750,2535609509748473419229479867263,309522645683378489909810049,67797605706495997293460516603259196291,276876482852898333780480900,309518217906306064357266310,461828554846816746537980808,304684728399169200084915083,309518217960349259883516812,4209143638755366494642367697805,25962752021863400093087530717975438,207960034568794951560467343,388084079850297963568534416,85080734004727866412416634278225384338,2416735832577565334785567101843,2278081712621087464774601806740,73112570400034631188710815706995168150,1393949454384046702456116168666933955400599,74445774203715787254945616538280203160,3783433726238289540885537297306,374785156793719442013098908,2535592586410672580881959850909,303470489178662211870266271,309522350535433719547335585,3723877189608053051911195857827,24339485792427016597706669793252261,309520579431796873013662631,30506011840789780536712617361970089,85080895838114635599865756829499790251,33059303711606328693677,25962752096817538851017283140064174,658843159579349969531205120253056537891762,577178715886279451109385750502753301631924,2387036148129485328603557598133,369472147035064,229723357652873638582653886,32617194543530491057087,170161711735163211439886776132865102786,3070233959825051595825124316099,1663987281658921707677504771013,2416735833167915194939288622022,2535609512847994848568916415431,19554233678300153756698561294373832,25962742157029450015565003040396233,3819512132757787594,2535592584787124941598610723788,2535592584787088910602568504269,155537363828188413600471696454991483855,24339961183164980600127596876305360,2476149696628070683185024570322,2228552017806835285576793920468,25962742176372263129407868882031574,272040631477986096472167386,11419364598742845947864640156965109543256462301,302267762492004611255800798,218841106670827709916255199,85080490189924980418096507144166085600,25962752094399687139728229582410721,17687925161664587275744380991050723,74445774203715786664649797383481398245,3723878398533872664338930373607,37783490022612004639722,3367337155682124784364033807340,2505882025615091074130676814830,3070196483124643542324197757936,10142403258357445348350679956886513,3179184781248305345582339822579,478752777568851908727477237,206050948077412309664923419522236617719,307104349142302925967627256,33507511276721658901699567054590969,256314707251099346485908474,4090256657200949340478120760317,308312391481989175639512062,3109856503120181183866148918271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 226757490208225837421975913689550863538226014784323487543504785978793143673113133785361190191861581965270737332557061636193978908485150253709387961553663764115614082501684543048624873502288380362928901568633985580344240181758109709871492353798448842255823751973862268488974852226247927229375600952276383693286187158727467444510620247042971214276901019785121801320655888121296381619378356660003910257315377103767109938408677628763005419598577428951685347200299455396636845911529180021005883739035135394077889919694713708580830427370544269041330167218086248335344929704391320194551758770369843969030345770116263972301164675777281702512629935570718997007752192484833553815755997661235570957341160989526499802038125593524309500965064918823684291140852881331229484965810683882982394223244643158705227722304366389502045723594489318048957028024141324597954066594538019276495236271259451214274241642529039432274660850672415087135752942055097509041871301583326282236081129412720661333363331071148167624712772224557659558199213603172254827094976172306490578669553319501840104168664362279148895914659334234328894988603908481051536111376085594009706910868205172304820905638324025220904398768968231942540255199363868140262794391985418091253469595524644879439684421392475970714563546537946674397649115154936955677038173256692438972409614737419135763286277808333272933390564932433575020093687368064037295483517411372447244682610485402196930686801962211738440898205108803578780328850079476487586623848783685114340696999790845629249350175376673981485669953505241433338471848112608758495739314149556350297632031594312800579830513005679734530196163149597492269512560692077620335754081926246814673201595708001773328627748363023756029270824115986746129273637049728402810383152363562028440642147160254466059967381400108031089676068054656279289853303080698874099598443478385236477963296059154835533924090660435423392866185209664865256654438214085201724883061218920460713364489487392467657060970715570417694520770961147160885041650744294208034724144892259983791487234870198233096638856663338584124168641363357123328772574122595587103585905712963343945961240093551903108701163118812050262926072527070569577159733943350113178572449723333964984047797173937837374312943988568777556623002206399972969429732526339556450301836262892359410874694899534206959174999645787468030549309248313760804934960308253365104583125813430421104719484339913707744327055294558114677954652574320684547868108033934335172799338757988608459573495430760375468540094567223419236000418436500109951001516433107891024789322473137848068989209038464824105484918188553382788104417301055027535534060920577759997159158197049974223180120636486783213636695297542920902504184215007053051110232791159745799788788749153045524882144822572474082479180640054636256054278706238824163344409666118874204053245186628211499610490665411485699778205908177156052681582586838059829662337336756597338350980095712085402581479496393126075569241277672105142189224781588675606789457735078949881486810557344274889193885980800398939043255603092799076679240547137209333103440621275866981228463706383188818209874730405606831230978560091754291209921689785737452179911611667709680646275783392231313934031508324480155887500415559147735151411357054362080031409755691588557614602415529448683400053889029631520077909454278851774616744517907611625795686133086742233263025279196064851814781487178824725195380361261483581077522635380045533812748077750635214082224192866920388225407295301427587040586597250612717098833717563438605698371016773712154957523176424712603627671965446580052949028056163942847707352279130438779861147255239945354898129597045566653507131628887660606781004214463195452828032147970748652887425816416712972514150706155885344237473868836837920689134480684961240812274216856547016567410588674969953633256188813097076199842862457498784384498)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10142324010852117916111627854058504,11240882405261345318015510950663505084716848207,25962752021863400093087526690985040,30698553024673011176533,37488323869908681135190,168830941959287407997953053631144268887,307104349556640688754136153,51652612997558112588891,35421856282648058958940,37783526058003408852061,37783489989615380239454,1663987280330666062377869644895,19960278086147424687330798748308576,442483380261466868974720097,379621155166037737070302306,272040041236183747312161891,309522645521233511772427364,499298908349725261288805477,3109852876490368361153159926886,2971186667866548685143282324583,3723869935610413561351290262632,1267792054142494204109090362475,8600633083084024112648552952435820,1312287004208619690570958978662070807172205,9087618921352024811390322480583790,84416120135610193864954839932163855471,70456386216586847059251190246918001776,383169562539996314090547665755661853008760671649862769,1017711554404873293105251045721857102048736365873599602,37339633152170874705013,2228535090779325331316591236215,2228535088418015971499210839161,15172975706337559452264304295023739,2535609513881102575485661975676,2060180080992452322434877002924,2228539926335264039821157897389,691534862065506381993547226121776928298177,421294366466054793347956578651106856010370327955901637069529421022,15416364608281867225941056737023199,568767850125938106952591614470014138351862868144821474,155537363610271070953497745215089546468,2228560484568226127152182826223,93546141257103133598481973929881635370149155706122,38169241705025311054130782945390270889496940698967106252969229,1743228743095197694121862141199,82218566838479671345881258260471207827063969158425,1842262738935684133750389151003,37488107697126567351581,37488324114002409985314,11330150700330685357889487678118792566795867431,10304078168249422613473980783990058,308313128414886849001100587,142243623358550576223581226246453073197,50222282473774241574167292959463649000370903687732502686078271,149553565999368174913347941166700074310,82219369763317445609812387722598224954527704192346,3109858921414632362678088963419,139587412267650652500119470722310728699917186733408,217135679207772286825423965101259228536627358888950767973546465886252460578157,20329892192648147287676660315558403000572190412881513175888950426492771921875103781745294896433970942008991166422194618013123,111910417730714984998389919534865567796382722657404925766496747736689637116183121528526335]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 11772444616964280360557730845906189103794543989363601700615760976474253128481468973468401120104234680794437162802685504854978534956502941846834775909468272091303653729857238929701035014513027122381219785608859240017656422922105575260510168214842873856726902391051564197699357270769897171797342688467534461162994158290181625716608794570888674906006880411855360506856950372195193195955819602381627965970086522214768723552589498323993431743640396342724702006427767187426859980859478668820280333349233612462485275490003286242682820970691860654444583221075161801334947820221836146611255859975798751198344430872115776025801706676282809406470661706763181445318653155689261167639615557367676104049643747663357710781813925194386563349539034446449395927219504338098365710708594364411571330838373456682217970722229931881064979608030385362437345308895332240960508105073725344675002726526342840955552137160604683911587951962022129898016303828726185572293184541320692816623879489328122464372138422554641487659463924767098203026579245625858298108277709171131819969918495510239509176100071598802959685137633438991775630671237576201885867862988063477253815260945056875890787702965976403266694783517133333526458069019830619755512325900655211544295043468540288262563891004498313329833611803262697911414487988877590615888580248587938049994613178422111217091887943374372442619474129083647689169124998610439708850977975556875985651388496715487223660772249308814232372175853659176008089899399200398745270569252710266204274472055246589328966876893934309889607604298192812292790556692359337902122709555459295536228843285356626838796830958065479451352052691158756279604965685158790125088311100842031652126526606288057087000919980634841164139070552787623163639541263253388473363344839154055268405591038121587996359081320503658570575945090538503061319028704682986894378809683689331459241830042980179775091732844307168379662813881747479743229463771747857783082614775688549171278870921773597254819004053000980673142913005320453935630349920104162907680678477835710321261977287558962129193627041055619125848470679076066794217242997956382354469281532217340131851267152797532790096538169449841982435447878558414440594128738226283762299324312951315670445190434387971785293864487789589705408347591882541515862111540840722840702492395761618803501457707282995120871796235172227437837044921889858177532927998840846179538956340341689942209083252551250042853332244665225700470639027490750565125238684027028655793332220110090338674707908961930283584145632454083655204538801231827916315290438428743428286763480186645197816907153694432877612185642103870350990343832005368739072944887165965916024010935568750891561417708780183562033606686607970346455077796905168590505969205369336663746499546871288786380037573022913108548212196131488974371239848622363511768169542392224876879867642274166112807781417516835166451779143458626985861481621543839446041368194054657424334382021157339699737490007525758340335250496078278804402993348922510940663493208606505656401174181757725324855760484748841819311066053170882480371420218)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [28272586346429247967701211232480013288586513003639490356589300604610549613,696982698705854903083654755735878830331775,3070244840157428127491186431872,150907894869622587603185731867889738111368883312520,13871934742031161713619331778801004199894816656,305893359197109194732148626,3109858921414632362679431141268,28272586346427641005125050966937234836054694820482409425198670457445554099,3783299521305050712448312383412,93547390278526606107273646893359747601744270727116,10259567954076958505613068772217239139932968910,231609027349935235113935368684376059572430382280732541914158590059877390620654,5836341715001833755856355517689057000906221091393008572403,5517606593225186015598863485392828476073710797616103823351,2169074072275526449099242215419,385092664044592352055670619473325196021783863415803314022607230975]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 22638710139454361574265537708759961717707354646327727586481680548730982628191423458676584442307706621574509822549497317527024141441517071644763430767109042920207608543102048857716516419963646257286214125291040564266262939055568950073123324782283103544995676816655106926828940356270768015602345414266737496292154755434925628987640189249827810268531665740030480625581026468587651881481864930142016829564823594853165614021213037587068887231475726260741449679383796644837925535677290089268354485918390346753120480421717097037832443653860771927955563005291749677035414835026272999145615495381592583004699376304631169343797459094512575759806319167422014834982025257707683648767740282690683782865748776465030726425964488000176214994216244040210611318340238369979108110023386082303952099495802523987921062488037580705720148887057575996802262263767003051910424217433088681548928073328055042078243315490089011212800155929362662914939812816450800484991500674074337797280032800326357400262056264014015887800004937171712352411952409051521893829288225539437815391539816627937921094846380736362109164394928375081723769572562206988006004556929838694527316861784376679570400150085419321719050195065033510080045715407451176941783730671819519411603679801670038726954162033704774193493449938284588606997565292773631771114859207282605254760356546089099932238310608481234032529082244494105980791054181845850517020445540735963300668614265322358789966966432787482910947580149755036360884612029799205309552406733221655235069136196385762890352786115078396126379655767253886852042057749069404169419583677264335445769031779869269413973824567024614038138316583916088700967702255373854705933721003946726261228663716363344323050380543277052199313267314633248151815785017154676731812949929281520093718467595033391669717427232302633718434644928910840047993851064145199286941295240894333528958319032350192070713312446241775176048864942422245519426342351281990075346045312662220704762746222265405783048552298066905505793400270108337338882646921319591053374589107838144462328547735083646654895887004719237587866985638517353986127300457840654105757524331101955187800568848749675419329795077973036690530684379753040421909246480452165341516529040222036923773962210047295962098800401482712054819035390437173293416173377395615845789665491238955673098441463681564640282134077258706532110289163704406673159082040927401847428998375504868121966386630493420973912582537449615649572478392650192893073128941783450070049518624872507269840024331667953164148417261669682330658499348311080179167424861827234994120319198044697787167063972392428776414090423587786528786267800374729251456416419709485086573259992780402226493409571391470810363400916526400372829403012698125449388036684538048338109153804756908630804632400190184603002640660792107012786346270706603028918929880201920721774399770042978133782435210413322833054360768617748034639466378647746984899794701)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [15543018717599084102069112358139941438759760013819347135949252170293382332650588215526,10304702164991035156725125017770218,28272950360011306627449303375866556568516259060170108770974376692061837613,3451243450491655396132698010034354537863984449050522173639678600419638,10385851542738602978499239236573521,19797890041790804217986280237177172,374785747035486605189781846,461828554846755158048348504,3080149569840360739476366956889,2525695107773648283055474547034,10142324031407546594694035724638557,309522350535486500937537888,379621450331966117467986273,33059411971728812841318,37487819466750415640936,210377887631196877067917674,290167877601823504884570475,290175846847588086878771564,291385954105731089848113519,2971186667866800910915966474610,2535609513438380717723344640371,85080734143406172115689785660422920566,25962752060549764262578407898847607,5709682299035464655925693517395745534259501445,11419359170842271994150201006772177949814954376,94229993865,16950613574683404096775558293548837881446439307,309522645521213707139389836,309522350535468914121021838,2525699946428766116524559079824,4090275999424091667344141687186,203120790380200595991828883,3723878398533872686337485445526,2535609513881102575481635445143,309522645737417289002293656,3109815400085126236027799542169,3109815400085126236027799640474,268405146651481248755063196,3119687488328099291270843734429,45749042318667342387615,7493627565422743889342959851498173790970648994,295010370147117773816502693,28883300214535330769677722660805030,19797969284462789789188843414657447,305892768649057673128712616,3109849250008075445639591139753,1109328481019049873395005069741,305892768721132859352684975,168166327991122438032562724325834365361,914746799889189085788320324952079732971961,3892286588954501474704605452730,3971514751468765812298149403067,4011128832725897981094921378236,4119731183410049247581327356645786747420179521109225576893,3921997159638240410497545673150,4011128842466787790290282617279,3892286598695391283899966691776,3931900670211633643501377427905,32129000735384866431295449568909762,914749458669699214114196137807873013062083,111664239264854285348731183386030512580,914749459643373729428114477731924622383557,3921997162146781427337320995270,8337278631144080628224158321598397676839615586908135102919,268409573870058940658457047,7493741914255329007830958923515170754182453738,93547390251275435187603576916736255820712723257839,63076437902490955397069167150305638538033176386666268803144176,3109849250008075445639590812145,30505942512520507732433790361704946,1742366690715794128486685006638692390836723,33059159596418252839413,642511599809138600658772494793726065514998,1236242590072362033366382571112953186400325769807600126,33102090926069819802331613185120767]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 290182211753980094677456327019827868511461966872943377338839784130764647716547874916566101350694980560411223248108827117160452507564574742838117932460270805633675539382111492891228217511461140704199986809602695886164629061403082702290608945829602681051260193083411797575898697817280047248938927611780095481384737607954606377394713149636370515808050657510483850190475088823244179904244304596943192851358502440290525533824386950575444620692725697349020279917184390935950711696582978523781862174366081276036422654531683274186476015702055250519189805226699910116371909937054325774293937601460582831785644390532114118091525900444962426122054483704003343203611478727078265678015908144860439678311955596894150407900048620182945600102564123473369637411099740999301891134235650945722954582593442056786379540737173235832945829540642464445793525206665070398773151906425107766190924283922938406947748194277782670695328003843565523828047386308663631565742107606067023257105058872833175697700997262607548147784652937839206571731734323285818649150977605300357872910546099965157958256239048777852786872467814973600490326298628361660153613478649531854887357875001961358152694187033698504776566903480864730954360644190637705439147477879042424861920989041760240304516002605670708124699403294221936192632128292041378423389672840877405155075956814831568492968654078407481676654854720617732243648639050185946345600630320346891292978068449576588277678093373941556146494527910928510040643087441327664885011425106643156139406287700553558638747196540971422353468586285264913869109886072721320826833096631794842596676328562037164994175147834775355138045305726830729670770719704823654589729027839828466841219564566978052290054644071473856327947821978583487251222603100081110403474138886990394398081812238609197347768306314708359511551284762486764686743119224754602323460701061279691793440300312908007428373484900969379592073016399983838623398783176469935999812295498118094306620438397985200940563634926951099497357901593063155013562745953565728775944774149620722782648897038903971312946782386213002843698049807889410122017754672884025092729218941676193823355072436871048292115375988692367095997280498777414805646034933000984109361450208401663974025857594637656249435931036145232430561135980948563627859230221488730174780671627732504734847779944450674598857134451650259671966322491991636361234937502216119413007656375863239136651274443028352167056372101104938025425472069238348332601304695137209127297427140076529366384870957015421054618327476749879653109894280642715419703552190884948520096410455183918269174268033164972547901627832914974020369269364105041749976845908396508858555417880033500054178435939269125102702721615835567563182369990417499403899907439427150880898778968601321774832688284675499400559399658618736294838256619208579612723642513747238430042582970545904752115066044670708819010429312278343181592630119291118655627481855924551887967146598072373990727618581768984108177667626346349454410157421270882242562913560578696640307527684654874493621655781093510398900794480227284069040980022023062454779976233955766812078931591015411381376219089856)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4040782583748739252703300098560,25962128096456822802567497016449538,302264220284781517737892355,22717170333582096497840501618285060,3070215825937757376390993779206,26861594019615182002696,309522350427382523064326673,26861305789239030290962,5709518932262241315602464264299583217519499799,421287737650459802626882940501090071991896679410308904704405314073,7493731031864753753066833037564560264401197689,144901268014102835470890397018098178690,3931900673015845035858402089604,200735333455356435668879971455225830025,3783299521305122723869572930191,696982703574217560394166525173456816282269,33748837860482896358188916876279030563435303153070324069636773,502896873064084296795560364007159652676395892986550961,2535609512109836822241314642647,13871760494860150426920839419245234446411766511,309522645521220304209156856,421296576054905508959769404770104640580791583061102583934639577859,20771683412635460674158075918195461,93547390082495381194818099038902450534555690375942,93547390278498024541278653993806224415254180174599,93547390213163810092458469008838299788354683575048,93547390245830917316868561501322262101804431874825,272037974534283957713115914,308307963849053923833486091,10385802025136883935279261779663630,80425190378338619327539685331330439951,10142413171556249846133802480868112,33507134947786305012361049418701585,8276074915343750101992632363326226,8276074915343749669611879468178195,85080895838114635157125884663571356436,1897341152050669446053358442155754570161103517311932023431305196569016398028643093,696982702518977619131554384447720158927638,658865096222756314784053004264524372417304,2248712171553710565360928662068665895328537,37635591797640520964890,4090226434055945436083524836124,309522645521207110069623637,421300191665505091687889374184812408196647258017838595218519006142,3451189146832566682164049063298841232579700791994896849394413213588415,2047287607698993388079977440638156289022913,516750705292066651882992755506507499082215470410897435020286991303,3451269778564572535428641738722610004580909481092249469660138715388907,170161873905299893425540130646214843375,9342637634975565623244960298562520709298624466033893448703]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 18128796363547638577532903832469437312426502667217347722077360284364219763928845648020566702795509787272420652343135504040525592421801653828099596223960583684518753575294993183766665872283688654306423981858310082109939813209405941779141313505932492511829710444890340850454834228542278654036073929060220575229570389058213561042542566249110802641515526178897426953488792769058093285725969179461555068966192743563917555103124466963093582103889707889159656570073952167061706240490467907056620467367571164031493697550813862057592476877649432609920072300169665989840720468074596260892847708531147628439454991597611196011707765913168239093170028026664937168728168930244264437832980580482367961866557798868490942276894423215060170042993114315358564387587629587898909338874469248534564795076321852042829118888434294112196549089816808369612659258872965697521569216634559021297960372217038050299373025101941789464753702336402780149460708346823560766911230455767312650445774804037401697198253398328128048886778721705916776415943429512285868410666206069425425315188948952478153364095350794385805281544722508948138673559099483356733548916221615568896925443706146862780786797348389352287821797289892917284369903262350835533909476697602588377249954942522035658815772637765661010550802964666359512103953428460756434428544046054745696165761821019249350259187902922114683773016908478162556747913352853364315165891280917653699439824047123210821134096000935671463921976417094176613334319608009708659800910230741607345108206347168202024210457853751510631243197054809650895907375026867614529280010115184916573971037773039676029454169739625897281326390191312494657034724183389306805921804617127385595348791776982153445063005528131692413999625838606987089451075558926130234635143676719076101111411951604450949873859627816121512223842328155434671814948403517702180291688173633602470984100616132255287917493833879204369556965970677901387360959957539819813037623801727296070292774781015440975575648432337271843836299851462291905395216554125295125600974081898493227395603248012260573301413441346820312728559195418234258859393757196815746938807290341873199411635762071955205949735354208196435231396029936748222364855759069667753038232456838423485154504856182536829161863307339898817433188567390338133591257099998565875248038114729467263900266438566388228155554660285820704490672628104479244709137473048324488399308865390548833953399630258837075269038022745102019006987901174232984023355578553937411516539196597790193438899306275241381100300051686624734273983166546438719247999540436236559525535764605103083584177275738942578420892280000419368668312400532595549003264174797137901334105575897126561020400812556269556500292914009798781265353317041948267126209304712602700147143430815607675754610118673318393134195015386710425654854003362066884663432709648091238452705642099972307204432183995587988209275451985810381531586284968537595390134095271406499632188607778991755885131498731286720278407327556387549226023381028981301853480423327056873853984649357636776220414697336735758954663151328681462090984966101493215091255483922958459203749572)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [19797979183146072394007623774641210,2377097571032865119578751245371,309522350427358332196887613,170161630516290346602280474172166970430,3723878398533872721526152502354,286547594045645037872880723,2971186666981141018193452112986,379621155166037741365795932,203120789515454487659977821,34805684582175295042088001696078942,29856974723800339592255804840254562,3783299521305122776650426031204,3179160593581084904376504982630,2535592584787124932813792484455,13630363623013585523299123900587116,168826722296956065632335410431887055984,93547390327539895908497421593170778891100869631106,20528175646692768309869865262652548,302263925118853128750177416,11419370061870313955098728020074505029800959126,150909946456512418366079723909437490481805225434305,76738991254134389039796247067680256345210323833075318873889990,10127206492516678355345433716326323414672706189822327004365,37192959791947214527695,305893801810869588326653137,10127113704334950619196780080748165732237146098005663554772,170161874024127631858132807750627106014,170160981320802880477821166983538056425,379619974628471217819819242,167499928616218483984151032373395234028,28558900509164714061609924083752174,2971186667128732985183248456944,93547167271083262081574377444760550655173210152178,309518217960358054099688696,25962752096817538851017276697517322,20771713137705284642493839025904907,93547390213163810092408826887021966485431857880342,25962682755250377431154673724071191,6277676487720903755260313233757231427655325716688900365593,85080409060284147959775593087632186652,30107896884559181421853,27451890063096927395102,290170534095326230542195999,232139881090491989481659680,291377246269623190708034849,291386101247210526577270050,291386101787642481861729571,284123396131972642269044004,93547390278498024541229011871989891112331354479909,484804046810152076696493356,489639750088610593395318061,479968343531693559997668654,35421856179289668885807,11240882405261345119907619700345169583482510643,2525681811507373230873046687029,479968343874004520978750776,290166990302589734903618876,27451890063097732701503,275668146175924032565714241,33748837842521405673865238799901640819388074493639655877942621,680645826161727554313344897034982282665312,13630888574881387629948059094621540,13630789516704225927292148277976421,493266528664461552213302630,479968344648700631291534696,489639751277684055893876074,475132641442308505797401963,3921997160081160453030136782188,13630829135621776633729820454428013,111663752278976117483106659851211021678,13630829150130953333196330930281839,478759419207366377093733744,124235132800699481788637567141841512232165235105138,111663752279024479828661635635676355955,13630789516704226179506927188385140,111665294049139306073526953754504732022,111664239264854285348659116995899563383,111663751971966987740332351678644133240,421299992220590992114853650362322086243498466855914928732908723578,111662454066129125075743457971095608700,61388778450205602554492560649246440999398040116607,210377886208024209373011328,502908199746385992719821459568645797991413015198834049,23041896886558697577210145881333123,691534197045691902557500233384742230433178,114735372158022690602508448778315489670491212783005,4233221793419716382593569207422359775691698691058082066488737542348193,13630789516704226035391739112529317,696970071039894946382862043457019874254246,3921997160671600378576918289832,3109834742898240070094595464618,10385792149422749001145461331369391,4090256657201417730233872260528,2535609513438290645730796740024,2535592584787070889605378645434,443700570132328147255041467,30992789678531565426005931521187260,291380788044465580995550653,18421281297408637885939644489377604210030026174,309522645521207120807566783,278084522940468078199446976,278084522940468074441350593,278084522940468082494414274,2525689065358411601379708902851,6277676487720903755260313233757231427950527691452060704196,276876482852898336198139333,379611415068972046080712134,309522350535453520957971911,3109856504005696967994166812104,1393965407391843835816865542577257058672073,7493916149463856378594269355353508367538855370,253908023169185268706937721962045545931,85079273245348761317871070309357362636,696981374021574437365432512788460351757773,7699760486143915470076018877724405567505036132406434438606,9023836641491417616955254836820492286915566454601953713621,2387036148129485328607315795414,111663427720841018796305240895662038487,75530207811354491364332466015596309469226542411164604779175385,271419072950181132695906048202813260008460659156549313593239682301435555519968,25962128096456822802569694965964257,46773717306586240529583034647882011863333064154594,10304583255039596334212659381968360,5709589710994398601618888193412633170004647412,30505942512520507894598563736067573,2080014540567569833150925644613477519564278,10385831735697826784416850179431929,10304662511008142319449672326225402,80423567765763286565339722536773787132,16771870052986848982499217930693102550410665469,309522645683327904588471806,361493614326466972170329599]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2253168193260244773221986047587232049642929392166175987438153715354256528991101190258392792233003498847202903747814768218796175788643338844467695018213539583920877296533280330243393871846534750919489609359882311972685699625789751977800293354330701065039384546334011984642226972239637939305996468480850892123974545538741495552576857603244046485816076012646908676756455641592804911024234388247243300579713287177794697482643967709621678296881928914723368824229405083215541976581343478626717901732363727308837570829336800597361380380619131858123494110798275276918581606408571751860236937263434701288587593714795487381253609371282824733639500112565566552001177253326215863359521403946786718163670509442576029482548670199794570783069450795644667109439166226391750053611146956310466703225276342201678519227248345414566832524377288807568367591926642799564993054615196508634167628132920992682481515873497704175359517715708539346128927193629527994333688927613773175061311480542711125467051490674404879080052364812943197058014814874466620396153027296921375125264134112176869035410968672681505869494109272892584800306305224591619196540360177345800822495070742867491904499407570652015132649660473862518951971939210816631038036063767817301472790160498548561740540086824442695225519234948950383456766485073487328237520324174945597202991651504905689582882919125863415520025815091012049892618401637099477533399798105272744981141619388828682150991693634178199639682892435544162602574196996927129467730503312183514215408711186962276345244816692863424118645406448679741053887964062170757650168465289894833490679587271400925075959829931204092617246742388594238045803586276351594631627208888335959015889274978525540562469410782782391572061349824552673108946789056739096256182439050480633938419964791122678759170070164165866939938086400368092390726851590803906826083672961570674802082541862763566118168105203050682409222731226187578793129033007358471266227780540500551906833379689879694381133941575986424687836219056836914790001112695509320657333897426853690136589376899133303387390996331832875639686459326720766807221696001835671427725058211950079079436932382611237544771022510563983104984865822636413662753714189137847921803242201654044363157707280685109911959936941569068901322303975271461193312771459552757010818643735465809552981094050778175823448615303492257144258605644580267540589967134633356568990408288999960416146878115808091782907088591271863998931588537294531425628695064035690024707390689520095174590292001898095990711940976686037773368307222251007044693540700809613350723010626766384763432348265359538843117321301105009404142002154845355899018366914369571200069512187875727607032609893538583615473727120324046200205887166856921229466441144651419738086013710566161410804007374195357080736397656479862925353871275868431141248978736779324914487680521678315347709431485521300867285488927680373757269290910075377813569614215554348285819739198472641866932602244564381483748873733656371936844800515876171478282565072825433712248095011809341932339616284268650295026952515665503024845312690250971423376815813664508140769681017229241866491968691822862510779906584852603263801547169940835787580619864372464826356871210467627325631263835502770681435758532549180971325328875077475226536788448644526097222067944995060835819075535058180434478363701573629526029041438402660884855921717412936860869076201326303732138238912077980323231975385609033461458053996289635971484525801063377262523763147233002655040437218006718193360962293)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [30505942512520507678364206554193409,8337613887197812547860816732355852428810192463466318044677,1393964741804171484878103256286036161994247,33945864616756353703455,203120789515474282090864160,231612340673477189839852428860004757903950394794753199052873091581062400482892,1306842482686674560739539740471879649369680,19489294636437643112694469381429258661836862901493732614198962791630572683590787440232,167497494727028560819042673788036849316,2535607095143641321729660591842,28272141490852386260287889925429070152595300996076812954644841730417794808,28477513313932414715351006578974457,1897311298298370033617128605855584958256518693526441398024839251926034001991474966,280467096768899719512037530149366929751965846380619673744051994892667921932055,1897341152050669446053358442155754570161010959843028197843115205557249419692744472,51428074413417525033102443666179050925645034867619787443183395,208698937622595921024090337371296800569,51428074413417525033102443666179110356438327122790015998795631,1633519535644618195369436559016635023105982,111665375089701655376168053712367132607,421298785594716365071175218513339353169581190396577522247189569472,197456146290184740780248554766973065132449880171958095908632687411753000884553062585343955,81091264709727376477944521111415103446,766340952180144762397984854423572487739709391213436893,3026389329061951529382680159952980473263387040852109737222978083863775282563082977239123374128335685046965260587387756532,35453131294097921506839332152516695574555106893533078976938085925345098345805951521674966726430629701924212657903228959498239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 22941663956665644941502091387252540860242668780332167863661228300915651384168056141642831759679266537708410731581768536717909229065977225232592169765738275419840569099901149088971568935165618813729448085101580221122453236756800876536102598216620840082746382846909877254561711371719648377374103037565029944837366434946205054099543910151425570325806762795301375415211181037404405765533577400906875247016283696224231233462657394287840630236386660146776569140519800862899742426267219140794292139179985616480757512975667638043797120372662470301989276901387159584764456613457593810365549066675407470850762712640466092764917737210088729504319683395044895961733144229401317363337800805152208696223213550818045565322247986350489729684703155603339515251697928035334434033491114283189919493561701683944138001374366958979763244859228345312733634313483370856879734205475027778736580774508387637497088005335589540845071005160501490015313952488704861681496937008872077840848574731460339612468038765782877918022073809739181700205174320996357876403541258264211570594482459676018875435246846120692996444930392548034107476449484905914855285086802106493397992163431773763128083693915053545623278555954974360776135723501866469949586808930797149632804521991697840293075259858381909691234897145403611950043505700709006554148114686388778488888104905844243575386686491676437634155259318253354961763007796764057822929684331147182990268825436525195678835689660315322084258415946588637395008234479135701653766311401901240520371795224491831592229611283671952232005277337534337482721116543057798764673399084576638228138585468527413952638087535213614136750684193678952647742848093343546563957432621221975111954037538019766456241711104605036033221163814427083902477401583249627308125756985945097084088047124970187162576153640275227291647676170096452068276779383917467493434937156112495618546893634545735594627319311818104804985833010342348994200194400614853294968528928021614733319013093486548232379581709884460008117543017831301853411702822471620268079988912139251975934993043259168500403756002523109634195746833729402687827254618104328695916104912760511552537721146776924974213938160894577449597263191078068554053590676764563679953768300633155718374383821269452767585124840252253320589134703497008777425449931651396983095311524375153356001892406837127313782204256272866010478868787788022206800600317187693372789024063424164954855198066658472898142614580842012850521786177258062898458233438473064645087867164081573139763436834620003996130130499458419117114464164432248760559307968380499724838853336015544869898796587938785237617030538555654752140354293415539120152089637993058432771410382643146081579275000623189150519924609583761079327594917349396973987833254409849631426397400698492761416414025346419666382812049926398256469087559152428720250727129172539028725611180950239023344451248138751414)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [4233208602867750227692689103877369076147981121343864191643561473745260,421298785594716365071175218513338784707507896552153598042566992341,766338026277435649385652005873759833884458731646656983,28272141490852386260287889925161444846083182841001079825513964856629043680,1222348915545611086863220205096571360469090640681441863634345699674501095701082931786330546687]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 636803397381407590055603139560949943619327471549998027616716376072584724223297061028727720502198523907669639009655244348542897905890487085748078921290925454378283229361914857761908856625175386382633800628114564730971780186807751018778881275119633682631664775133439142973182854105049842691528514732993521816063232148418251475556631132333657477688204398711372256121257275347065981074141708732660616281218889985034124931164970032368088769412905335061056517727370320379696860183026646564844656899389475230557133305224435577218871256872789951950394752511145841244914513516371381285225768304485612456530384088148751194054983180911514035368966936254126963439976302397955506618419070027208343127960532820582951337529390162469540558342508274900557808420803727577868325987415946825266396758774583045890772589383410340599872548679303051893295056183633399829665141054595596687225462921046749250849220072258379862398628126537658692836158406753212765707491404881528634685952407359895254477672057355196456499973226154615712893493353309352377210703120438842531372774238168788016390596540360658757876226955109020807643519647572843231744947163538202870889492654371076357775172134883527498513739482780371702802950992350619995997261841382597930283688907166972224452240149791582944155138869758336685383262181580131032032387991684101636006599138483042967454966862933819643400155296533764328054852119770842515607958147248385986064933824991771451420753077403907672006226820483349928305918768483207832871614754563140869136072615925395588463246788669626832291483027182182129882540659696696338831366656593739405234145845937897577100866130247033502392431605722894873943008552778966547563736193965614959977328858846359287418750857988526761784395325694695976891159761674647060357483493015424788343146972766696608297514850572979147051974980092264790262148543024187470371830176193283990448012310548555033429916027018324765158084903670456173566691635164483031333064109530088865624292397983790163338451095774138715697203549410391897016618754759421287484123984419905770616027225328272907798661275449088400033590179760078654760986832674236545514798480748375532828364624481618049244513350332312846976190123421210047035013581646474604819834960575211897944818579254149923887723392775002408238287658497573581870090731816563575414536957161451412469612720587147495451972263309210722532999239024899680933785873983150384715313887392646196614479018438960082276561921853428292705794020152481655898998139765434634870008173921960730088403809832912865737846662715356152199436244585838709571558953250505433991992535495472374135735084627587036413870672262308097835370152226648157083648781006362584523124213911531099209508767310815536696609617416595640859451295715847146019482640216005503260518507523140492299749774)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [114735372261507746347761117054072914177113655091855,20771415946257989897001589383045781,305893801954967172131595008,6277841114919131473767388142844122420363245853066853786502,12750452033431816172746981708075723716573662323088399212338306068248761259883243864348963430507410,34536232493505190306707,85078461948960988030855354577700201365,691534193151132532921064790478948058080151,231605383093062748244278394269480585724669367712483835269162551497173106598809,291386101481397707200537499,28272141490852386260287889925473704314752533387598765392835030427315905437,309522645683385090199987103,13630888574881092229810505693504418,3109815400085126236027799708579,3644650234838872595242509935525,13630829139249882258147018019611558,5621425348169788456197264790718952320040016767409464655212052304438198,2535609513881012503499825980344,37635807906649076933561,4209129131350365186308995195835,2525689059306906763283541828540,421287737650459800068853645405606805274793887773253100517561639871,231610684389153695047259246596443240118928429974277588874015756367497614238656,2535607094258197599580034999234,20771693316163154627787610966467540,2278081712621916160096487089112,291386101679666075253613530,1393936823634754378801470007421177922069468,309522645683349901532931037,278086146560290300984828894,3921997162147339836302618436575,83564898032651635172882451695413113120103023319786072705344484,231612120033273665879016349305153285713477667094803401484445579453591676953582,2109668667310980931622802826223,3109846832156436216381241730032,25475914766627096899858909533479921,305892768721132859352687602,25151356629110853625134670737810419,3451292825472194782218242055426302285201928657748878196841316759806975]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 910840114614598887583792116735016759876114115322472743933500049748185873674212462113349175301650066812851930467333525063452122658618510507018938369659458989087252188612178927039620423686239413105702209763626364971730748867902325286624713261378784738919490132408416603230843554749146700595119621405160852889755327933616346804545018554930695935800911432943507480960923687320891862050095938648306438341663425668519067967823559310006279219798861807815294110886202568221784678266848543635224554064782862650893469925334037951828504344403060095364018530825666591086603703829368852078776714198203676874251799976355909145288391959717665120516947962019565428820345547224323112848314436625903915197243567770939443202112643993691274867076619793758076328071050503476184820016301908568623210714788610274738291388951222492440211090986118796907794490556580937014397403196618344557808817251120305843029962478678003122647039684981397552556216185307565293809966820027794706641791287311340541794513850490753069940063597396997907957505332825668715530809258395318091535322469085224593534558359544166208005259996614090200732060271398153705873690632376563556044055373417297528017356468062222101303636198222525863830067099719704856635974661126872126439369831432981933878638442248540548118654634432378132097513079669713685412901846979168312878073871683508014790834007217895415015659213114729218541631181475870653443303754408836993202093264460680085097025736304034613187720543357244389568477583979762339508034934452829958332525634696059907104441868460170645329909996082326097165026207779538732796189466640245119376152063292666541199543780272989317217355082494240246789333657477393451562988815254207854773948610505408020292278853155368822247792677796218527418310551224581117253142312323050576075805702554061614241140736170198976656384915468909556748424327021553324523812466735646769205135072939843190034013572799613863080576524220559209910641172327465541572657594407339886184126252360577572254475906795824728362910986775493501630862412983557752061838851964874899590023739255441644218929801908180531585466346094394773979852018142442659462673857259580182671742790709978209443340698300418640667083580964669776951859101576044160184589668357526270332738124540917609958905545762857730548773768419164178858016711870293830352608240973715926549334935414274457744408140899351073682871352157216976624127815654914547163651688076602584984894878425844058594375142020089719533302175079416568016660212064070025591803821282614288655296540924701241869267088102156201720671293639619226781615277085834262054902281510295172035895280703063538440849254050184186131245845599136840869314804536152695630156328491320686503266806707967702851890152699812454792479027957731042275411341478687690719078721225613030999952994015071396078505369168070058137589816241774343615783575068795828766315753751861218145397545537484980944917356543409550801396232920330291219577106596482372740046672094580984171894759489649)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3763492480381408793662777598981,257527913490109977001731080,3070196483124643542324197958670,2525699944805182400079638373393,272039156062703967096022036,20771544752475598581801618116977685,20771544757314843635122287049712662,20771544757311301860260134815802391,214005698540157809305330713,308311357329288577345135642,308311358410152487914054683,308311358338094893876126748,93547389957270804498625313377141097384800148169758,305893211514931659154924575,272039155990646373058094113,214005698540230395326374949,20690395310649797015925541368505382,20771713111114525105717535629911081,210377887072750523273978922,20771713103853590571646161568146475,20771713096605938738182554352100397,170159439798244619835272414693069956142,170160494651914736430610593104367199279,20771713129249887617045313239655472,286547593396996915873457201,305893211316773275550622770,20771693296818570590399098002875445,170161874024127635990095393857893311542,421300393807946589370139868881657400712257035450247420313919726650,20771713137711778058537358756947003,1393966070626449728893289681509158172763197,170161873746816970995601926929207534654,281713514260802380607267920,1393964742534457083734110066541747548464266,51428270572846755866876313534598605403054458887482053885863130,51428270668631380969759969550441242637916125789203436141454737,51428270572846755866876313534598526165220538066227426944263603,51428270755432886214116955668394492222601606892608581733885412,51428270701556089855550550491733854549348549656012284469618154,231612340309517909833318791632000054207370086290520440013563931966261796185591,28272950360017333282636406897172069060763358180520219350490360167477454335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3181848554083781314591598584679769475405476690312838952330058729529613107409803424656569157574062145509427527633216520920174997919808828513063016134281581886899989997183660398557723539117981332994614486175058500277888992649818984038305490105590564970257029674990436008616267980305754768542381644752736293692962778784705268583316439350375854709631214926851512068926001389012603308830229717207643497982272971822861194038953363854357254134618445698100965009637832052761707052382930787863214654970551226469060354955183082492608253631020870351000506499770501259119672059711453962270720289393555794731734391058344928100736852594615082076920010391582578581559939906133037660090570796305931387149752279935671806885274844542290604699498555323540684534729148591999249644132631779637002319699218532062251831152275166581985344878510672616261558267837277897600003190251264900001640865341732504665298015280819287183800724845976315713455703701546527271055934528489359685220046923903514635319565409913704057152194939837768363099814046244913399486054742843688290265511544263454176403539693311076536614351369763379941790905524473471505663628557277141043797161495251307990228084077979337572548142167982700817540654871787058888573010695054647489028838364653995666985044393095529772698281378759983476531547653541214419802269198377205153121425320728103298623199693506055386101865033278024202943287400205814691753893184539005615031567213662876748666438832351805942278999527768012850248824533554877670011899672981911921949849337581967602316819751674997057950823614753703281302736141422606721119002286962077235428974241461542755607168127242952446418325450161632680126927333821442185345585734407789602172553082594791706012441625719197321445534234445489096085968343645714630466312395825214112275918951048169886157240458768587005267784986192596532985715544869229640485281607603349133355775135669399883468003766326904840255429519533554930079930593744391305948954471615757421303488079953051086734452141282929731690782542019003674119903904322527998322934086462975969198385352254520760923613600735911181390622231074026864364871716440036501388762373159497117301579984353744101869930774495255669039013930030715427932726027640958649515137799182003529654518787261383953010062658813793339282645368047614915234071476427995195736522274137158394688146681156101496636352589125482390465619198634791951304168942455978888986413880243296335636288968040816282486887753491450157426318331191532649934864538011300346825186516830990382794626472453323077505484886946232191512154109414164264261961700445867345851022761427328490371307020779148047799943277488070630748046398724659637470134385499947295232690057437547331639558126363172910337700657571632037558520134982500979762252984428967601084685739617669941593429218132007129545236887329290346285020044432451155206151393606783701034806187884744869774750330135739223203158676351558222000247994603896199622555948454708339534282211536118605397014650529937644561109350737160753651109169728996417867275359268115217653568388055058908594252)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [305893210415930201552987726,28272990846012064387025907197444085910258812977637737780699205594208183902,1393966072005653598872320129183555293292133,421300393807937608807909240211270156236920390989853446320813942374,85080409535702689889463579377669154419,6277676487720903755258316876744821230363676723961572271751,20771693301656340156395449304229536,1897368297558268571308164872507183787770178736329389476812144772953540640979723946,1393966069733954345421607748776351843493559,14006555826428095419675884380261888324557973176,664274385007897570729283539275122165589691,231612341010535769981375687165450865599991957385384688377453772991435685930690,502896872796344648096510657973820746892946684167235268,421300394028506203866046100833490998201926087023418439867927799554,51426725787409643563076131189679102250452219919128772991690542,33507808469375222360948313726887729,20771544757306579349538929913374606,43204940484966877989668929101764437925,103774109878056204837932339065186504806097463322540,170161873875574831866758060778026444717,51426725814349869243963009146796887965191770921895528074487726,766317930629993134186806219686475238160929258254280623,6277676487720903787933401984366301189212978294647805618096,51427510455058486386002565799657510215487048796266645171382193,3451189146832566682162951375833560233730454457083841405733937225836495,51426725787409643875351919451205054351820293473417592965081069,696982698705854903084097495619041485629422,2264846169735365063273984746676734122922176577047478363981737408571384,510140161607416394474205146013307606922314561180577931825161086975]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 616830648556771251309946345361884131004027065633621222021319882856355084830421825190961125174897689856291362273776662373083392924834604149160695346816704157323602597023103114190907750778718043550560744259886903738734564586891125180706111395865828005978585082202029683370822473017716528200309415754112665885620936806105960729937399065150306358542414928778485853099393762674715236807715574092429708201549709388644541873340744943517024749906392411130276562185440305585912366094425057656685734240707770682781830560162961244490817615612757453303167872046573981516600709964934784519279778195241390535851169085250504786208690979891132490236480899756358393996023159842815574508265509627592578996511536984024720131121787489244064124307473513962899315338220982456120030600522664427333788829371902152049444671546780776255172374011676439581383840688366812891308717440344830309952499946905843386655114777076940744941764998188729076335571194563157289065028225830514274529581060649642579043525528334600409533779553759505611856932907284459076381680505478179151932466987079931812342647372943034126934533275467578979264856388810243244329109896882375163107056833437335982356525448923506404527419053103950677198928096993827030157472158361655159328759162387177851778126717592667811047786740637046046898429830787371482488848306102896515213721324896988858692589811779937383672092701619708506869081545382268536289120674352665352124261963160892848804720334164982851288257258049707908046159889469180368147070278616597523713483251877909139368856977345580753218798304498680429004394091713377699416935903393030572859695039235042575227672701444613353681028109886464961044533643745391572139983194741623262258246779205936457665803309684802454406530657072456469294488100615390494301309920363116689764931868406824668688201593676636230854790745397491490328743453002636337596479746443932920908362701855485574054836985385172161094206555427842954631577584992156013964405905037686965151961983710037593698720358316972044402820093898575889808639812613415216769844318226439381374175758609251404477346769927315506716631421407497121538475664877318567389129900372226008064100809229816860925966965049187909372426185248370723579066075029731099389456689899466781899476583222172031895848012573518327316674012728216134617460681728992932295594655674096007869666968708078449309587948850308191271626991692122264443668724960286008413760001365111604380259260926672545872590152619164836911761589888408407397755866943088921445959258274166554714029119607473384239226345295455471284415348309153015500890714842401104204451429055650676317574786256843687971992077560240900625765112947433482281639157927688368530161910590431462772434970322461580540058556684769530507380025443518037735032932048611225000082928335198471838443774109357303725832701772095091925476721971887678642158540078542181467936270624938195152427160303206075083121917392921529316556936196026292194549452797029)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669266356583763037868614071684345816559823133]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 286 s12 10240 (Replay.Compact.unpack 286 10240 9982925696979906958527500536006666346577702420214026859221468772581425748966587549575862059292052738169627934089658498959695156457088979371616124945306821668722545493427158504685524837833845689655407106364439555364080788021031999019788341444393754699096157181038702814745815737606861104511647366558001910977183643861753138983859303542526948793211674521726109155552710865979580258631886777606911775751461809211283780193113134907334797776854663282371666686582573355190048401562321658704739828836625911587722921124778615247431491614715447253891930598329409210752894518422799387967708901974842011658296732669875291908803557755544549107991718578667350222315913764416271362629204641158967458650213949122266422380296209492144617821227391216723693220204693584105954078700041288167568719182048949430691215889137218543415338947101087936883934598478141546718370230764707360897255093602140558550976445364310419444181783931635480066081443654775632167586775281688311449460959332992682136641071622830428228612727770451120881724437797568714772227086519890057358763291882835304095875326544571184343593465906270517417105172163292343357509915617038880144803203269841920180509322369143960577455418310011836234572708698338015135554237452083690168999043494077964890712123256097506361108777696112442277444448028568514655102754855278136149194872393120118311616464597712311860318329337006357627374778632450033122480349052167023129258820921138334615473748559433850861647244860430185889584051832479415505060402822515003105995293596152642697411476832035087326609996089622531556848719976757020344753078896)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857282091555546959302911119533749619858222229471862194176 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10525
  rw [show get s13 10525 = 115792089237316195429857282091555546959302911119533749619858222229471862194176 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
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
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195429857282091555546959302911119533749619858222229471862194176 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=59 ∨ i=65 ∨ i=121 ∨ i=156 ∨ i=168 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857282091555546959302911119533749619858222229471862194176 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857282091555546959302911119533749619858222229471862194176 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857282091555546959302911119533749619858222229471862194176 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=59 ∨ i.val=65 ∨ i.val=121 ∨ i.val=156 ∨ i.val=168 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
