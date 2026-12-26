import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 1089541) (.fork (leaf 20341837570051) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108312969388163) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 22541129293829) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (leaf 7379454313395251101828) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42334217707533) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 95117487743109)) (.fork (leaf 112711552868493) (leaf 1171471))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 25840603766799) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82209907429036952849072140))) (.fork (leaf 79724190736521) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (leaf 7674638256168252833928) (.fork (leaf 82814444134824463330082835) (leaf 85222151577731)))) (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46731190509587))) (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (leaf 117110136283269) (.fork (leaf 1237015) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782210711))))) (.fork (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 88520954929301))) (.fork (leaf 119307280507029) (.fork (leaf 119307817394327) (leaf 6789122479188201341064)))) (.fork (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 32437673631771))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 50029859676187) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 120407194820755)))) (.fork (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))) (.fork (leaf 18143888236557) (.fork (leaf 51129505521691) (leaf 85835946946058649289785356))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 105014166282395) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 1318945) (leaf 18144022470673))) (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 35736342749201)))) (.fork (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 35736342732817))) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 88521357598865))))) (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (leaf 1335331) (.fork (leaf 23641983311875) (leaf 91820295217283)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357437477) (leaf 55528357404677))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414891845003001860) (leaf 99517413499043))) (.fork (leaf 125905692565667) (.fork (leaf 125906229436579) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 31338833174565)))) (.fork (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 32438747504683))) (.fork (.fork (leaf 32438613270563) (leaf 58827831877675)) (.fork (leaf 32438747488291) (leaf 58827831894059))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 129204361732267))) (.fork (leaf 129204361715875) (.fork (leaf 1417261) (leaf 26941055131661)))) (.fork (.fork (leaf 59926672416811) (.fork (leaf 59926403915789) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 130303739125901))))) (.fork (.fork (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 1433647))) (.fork (leaf 26941189349391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403519221927))) (.fork (.fork (leaf 8781505959783715651726) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622125))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 35737416622121))) (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62126769446959)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 62125695672361))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 91882494582086001678942224))) (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030849681)))) (.fork (.fork (leaf 132503030833297) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 63225878437923) (leaf 63225878437907)) (.fork (leaf 133602945179827) (leaf 133602810945699))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (leaf 1482805) (.fork (leaf 134702322458773) (leaf 6936804533563976614036)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 66524816023605) (leaf 35737953443865))) (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 101717107974297) (leaf 94902964506261946789871642))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931)))) (.fork (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 68723570860061))) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 1564735) (leaf 35738356244527))) (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975))) (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015642808479) (leaf 140200551833775))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 9371810785588751483038) (leaf 35737953509409))) (.fork (leaf 70922862534705) (.fork (leaf 96718788228421268288176160) (leaf 55531042054213)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 55531042021381))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 15503794375) (.fork (leaf 15503909063) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 48933703852103))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 114912455614661))) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 44535388921925))) (.fork (.fork (leaf 44535388921869) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 59928551710733))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114912724082885) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605361361107) (leaf 133604958691475))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (leaf 9003002017000365523092) (.fork (leaf 52232641372183) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526963769429) (.fork (leaf 119311441764505) (leaf 123709622509721)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 123709622395033))) (.fork (.fork (leaf 9150593986187843240136) (leaf 52233044189259)) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 121510733373595))) (.fork (leaf 122610245066955) (.fork (leaf 138003676356811) (leaf 122610245001371)))) (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555816989))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 51132995575837))) (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 139103053717709))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 52232909938719) (.fork (leaf 69825364451359) (leaf 105784551419033653416149022))) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))))) (.fork (.fork (.fork (leaf 123710025162911) (.fork (leaf 122610245099679) (leaf 9371954918371161194702))) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371950412022486253726) (leaf 1843297)))) (.fork (.fork (leaf 53332689952801) (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212113) (leaf 123710025113761)) (.fork (leaf 123709890896033) (leaf 123709622460577))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005126304))) (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 63228831637603)))) (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606435234019))) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 133606435217571))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 130307497681093) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 9003074083391570215076) (leaf 61029942616135))) (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 135805324288199) (leaf 128108608413863))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127008828350631) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (leaf 1908841) (.fork (leaf 66527500755045) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (leaf 66528037642281) (.fork (leaf 132506789404901) (leaf 132506789388489))))) (.fork (.fork (.fork (leaf 9150666052579048063144) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))) (.fork (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 9224444023324234498218))) (.fork (.fork (leaf 1941613) (leaf 62129722712109)) (.fork (leaf 68726792478821) (leaf 59930565189677))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 59930162339885) (leaf 110016824881924623630630988))) (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 132507057873069) (leaf 139104127639781))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773485231) (.fork (leaf 9372022478413690945710) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104))) (.fork (leaf 132507057856721) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679251) (.fork (leaf 7852679219) (leaf 8255365235))) (.fork (leaf 7986896995) (.fork (leaf 7986896947) (leaf 8255332435)))) (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16309313747))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 66527500640313))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 69827377979507)) (.fork (leaf 68727732068411) (leaf 69827243696219))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 9445872513900345131228) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))) (.fork (leaf 9445872513899808129212) (.fork (leaf 9445872510601273245884) (leaf 2089087)))) (.fork (.fork (leaf 70927023726687) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 116061638510497148659695712) (leaf 3162371))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))) (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (leaf 3293443) (.fork (leaf 3326211) (leaf 3350935))) (.fork (leaf 3416479) (.fork (leaf 3424517) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3244303) (.fork (leaf 3326223) (leaf 3457297)))) (.fork (.fork (leaf 3358995) (.fork (leaf 3277079) (leaf 3375389))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3473693) (leaf 3490077))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522845) (.fork (leaf 3408159) (leaf 3473695))) (.fork (leaf 3490079) (.fork (leaf 3522847) (leaf 3178789)))) (.fork (.fork (leaf 3309861) (.fork (leaf 3211559) (leaf 3195179))) (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))) (.fork (leaf 3506477) (.fork (leaf 3359023) (leaf 3408175)))) (.fork (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3211569))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3473723) (leaf 3506491))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3342663) (leaf 3162443))))) (.fork (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (leaf 3342667) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3359067) (leaf 3391835))) (.fork (.fork (leaf 3490139) (leaf 3277149)) (.fork (leaf 3244383) (leaf 3318163))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3490145))) (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3178861) (.fork (leaf 3211631) (leaf 3285391))) (.fork (leaf 3342703) (.fork (leaf 3375473) (leaf 3408241))))) (.fork (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619))) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506557) (.fork (leaf 3539325) (leaf 3359103))) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3506559)))) (.fork (.fork (leaf 3539327) (.fork (leaf 3178881) (leaf 67))) (.fork (leaf 195) (.fork (leaf 10201653272) (leaf 11274616839))))) (.fork (.fork (.fork (leaf 11275395112) (.fork (leaf 12080701492) (leaf 16643981319))) (.fork (leaf 16644104312) (.fork (leaf 16912539772) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (.fork (leaf 11678081070) (leaf 12080734260))) (.fork (.fork (leaf 15033524320) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 16912572540))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 123154966773776))) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 92369177608216)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 92369580261406))) (.fork (leaf 123155906297886) (.fork (leaf 136350046027806) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274936360))) (.fork (leaf 13892911144) (.fork (leaf 116559507521576) (leaf 123156577386536)))) (.fork (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 125355869110316) (leaf 131952938975276))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 116559910174766))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 139649654702126)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 136353669906516) (leaf 125359358771296))))) (.fork (.fork (.fork (leaf 131956428636256) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 139653010145376) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩⟩,⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 21, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 7 1 [6, 5, 3] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [12, 15, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨(m.upC 22 0 [23, 20, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨(m.sepC 25 (by decide)),⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩⟩,⟨(m.upC 31 0 [27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 49, 1] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [44, 42, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 39, 15] (by decide))⟩,⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.upC 47 1 [43, 39, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 40] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.upC 62 0 [63, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 1 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 6 2 (by decide)),⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 10 3 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 1 (by decide)),(m.bitC 14 3 (by decide))⟩⟩,⟨(m.bitC 14 4 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 4 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 23 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 44 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 4 (by decide)),(m.bitC 45 3 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 54 5 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 61 4 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),⟨(m.bitC 63 0 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨(m.pairC 2 1 59 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨(m.pairC 19 0 38 1 (by decide)),⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨(m.pairC 47 0 62 0 (by decide)),⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439811,43759407108,39464570885,43759538182,43759800327,81367350284297,151742536912906,327691245096971,362875617185804,362876690927630,362878838411279,433251877556240,340888606314515,94567933251604,367281180872725,499222576205846,376077810765847,62015180825,62015639578,178140481753116,230917039886365,195734815412254,230919187501087,230921334984736,459649822396449,477242008440866,512430675628069,477242006474790,512426378563623,398961164933269543421546537,58794086442,63089053739,55033827372,63089512493,63086891054,178141555494961,178141553659954,239718501879859,204529832726580,239714204815413,459650896138294,486039175204919,521223547293752,21745864762,25503961148,29798928446,21206896704,32174977212080062009409,208930563919938,490439906529347,490439904563268,208932176760901,208931637792838,490441517404231,486042933760072,486042931925065,490440980271178,552014705430603,490440978436172,34536448719079703908429,244119770468430,512434434576463,525629111111760,543221297156177,512434432610386,508035312357459,525628572143700,244120844341333,239722258862166,244120305373271,525630184984664,31947657305,33021399130,31409672283,31408623708,31947067486,31945494623,33020285024,26576785506,22281818211,66311589988,67385331813,65774129254,65773604967,65772556392,67385397353,66311000170,66310475883,66309427308,67384741997,67384217710,60941766767,302267762492004626020765808,274910391472241,266113224183922,266113223659635,274909317206132,274909316681845,257312835670134,556418657849463,556418657325176,556418656276601,538822176313466,538822175264891,538817880297596,279308438048893,266113761120382,266113760596095,279307900653696,279307900129409,560817241297026,560817240772739,560817239724164,543220758712453,543216463745158,279309511921799,274910926442632,279308974002313,279308972953738,270504289996939,560818852565132,556420268658829,556420268134542,560818315169935,560818314645648,379611858025047785011482770,35421856273850892062871,295012731564574974149791897,295005647204103767823323292,311907879299243541086212254,23909610725211147210911,4026765473,6174249122,10469216419,36780085413,38390698151,40538181801,44833149099,3490025645,4026896559,11543089329,37853958323,38390829237,41612054711,45907022009,129756063436986,129756062912699,402469848453308,398071264547005,398071264022718,402469311058111,402469310533824,31289353326164871090369,33650536567599693697218,394124871286943072905269443,191337842970821,200133935993030,186939257491655,481643276636360,468448598134985,472846644646090,481642737668299,226526510551244,235322603573453,222127925072078,516831944216783,503637265715408,508035312226513,516831405248722,110874169555,86178107604,2476177510334501902959153615061,379619974628471217820340439,2079954478262363281442927644890,111947911388,110876397790,114094936287,3783414369405650210799482769632,461828554846755158853521634,2476177510334555939557612818659,494455678061052546466844901,2535607095586705494856107430118,23041778044314926414897535674814696,2060145022143449308805405741289,116241895658,116243075311,33650536567599694778615,113023684857,297423793991242605182685436,28042366043830084112638,229723062631056051436032255,102284431616,478750269027835068952154369,484784271504135513069195523,3819501137640591623,113022505225,27747218134252147839243,3783299521305122794240196153612,470287788290532664729211152,470277161668759962972721426,67797605706495997883648211980384342294,309522645683378482124132631,84567036185,3119739471842978618173023195418,461828407236833154376339741,10304702164991478401066422056653088,111948763425,28883300220580992939598538756722978,25475914766627096899847914416869667,111950074150,3793203041324257920268678074664,309522645737421677652578601,3525797111177821447951515521322,114095001899,295012731672674566863458604,308303240906033340366393646,1881880445346907620353327534383,2079960525695456527984223686961,34536232493505190302005,2535592586705838537843216519478,2535592586705838537842948084024,2436495720376259463441191571769,37634654943360616010044,309522645611314291016175933,37193104116044647141698,36602664210315653419332,23204007592449161808782309384982854,25475914766626949163754738743677256,23041728504950476403144989771960650,29856974740725743986936139547644235,696982703330798953933988280747377105998160,3109780340941191454815375233362,99062550867,3773395991840173693417729036628,70456386216624323759461067773664432472,111946928473,115170382170,461828554846790351815905628,30992789678531565930457468298039647,30830520495764186554687255288385889,479948568225676996370370915,2228560484715746036546330726756,70452816175774495827795735522111000935,479958604479581744309408105,70457359891139638563532955323616924012,110873776493,309520579431803470082249070,696982703006230821012279327862065770959215,84567101810,461828407164757958756634999,114097164665,29856974740725743986936139279012219,115168153980,3119720129029576518541408604542,2436488466673677722497690833279,116242878850,25475914766626949163759140548284803,3773352469772257303688145932679,2436495720376259463445486866824,30506011840789780536692826153062794,85080734083956028483959120700346536332,2436488466673677724694029635981,2080014525801965732134944946546010033033615,30911659965154702896478035426972051,3763492480381408725488492253588,3109780340941191465814249509269,25962752021863695313034906650448278,3763492480381300654490599133591,3763492480381300654491941310872,25962752096817538850997489246409114,111947452827,86177649052,3763492480381408776077034000798,67798417171261757632956485501488140707,36602069592184570286501,257527470516024240295743910,305885979580639835958940071,305885979562621034839183784,114094018985,295005647186089369313841578,461828554846790343225610667,2416716485041508486718147039660,1822468994867658184605565194669,24583548243775866126092999677252020,2436488466673677744486849548725,23041728506159402222755220095013302,305893801864919384413311416,168167463934809637964037388131861565883,3819512132756869564,25475944477188039748974511996178877,111949287870,3624823851101936661010415194559,70456386216624325530816945786311741892,2228553225847625515833628430790,99063206343,379620269776376397172642250,37192743713720954687951,696981374102783361978372380764608531010001,116241961426,2456363213788789816722162225620,2436495720376259463439580762581,295011108088938300936131030,29856974733472189105270564448539095,36601258895891119215065,696982702356688631741398027796764844823002,23909772878986988360155,32321614270791040504285,3783299521305050712447506158046,696981373615698460698393135481845781008864,3763492480381300700669818606049,696970071039894946381681397786508253991394,3793203041324257852086071235043,37191554706249824997861,3793203037191682791817545257448,3773395996563116707419159269865,3763492480676610709047746138602,459410703171527897864081900,295012731564574974148907502,20122468014151936081470170762875375,168832077823759745813491072512472945136,168832077982235416016424931582468198897,20122428395234385375023702493401586,164842446725083047634418952395508453875,164843826027984597274853910944889475572,168832077833669311347996682537913848309,164842933443486361971040712909192466934,3763492480381408751883483222520,3644650234838908650420291539450,32174472690159777059323,32174472685761461817852,27451601799733551108605,33945143970446965805566,31583672463447323906559]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 34864005024183545114109497213037463147936072126580145189179094956110522335424825020310664533872910767475320304492978070965697779014538591731394395486628721549451037738106819403590140346140158987919940081679408820742620653780304438071373175450477664350726629863759345010554787147046714194100870181706212655643690982887023505374701570122173362120335924247732450912940163634341156931320205720108036702510471780471648264220985508594063611498513122115140350741616893587319247679091984789919016586135695726232911432405248424142893329956252235369222417345834240031866289665320584991918040278840972819343616557185710061736487788558536204547793979754781429092263540657718039348215558022325414426740924171030991129852309073639209786514874901023549057371931089450787656198631369880060637922092190793727891170779351563865961893807390010223945896938066384604622286106707655636734697663022362881214913461689049748805849488905684188409330637322700542423601267409349238305416491889780968702221082865648107329246988714025915820421041437364518651303100210133349181657836203911981961798450619242952356846644161416257202171632079319643516774140261823171586480832273889518035288363446243622973766967345906117879309634595549883203040349209002704105327760696395359136321449672073719042758158650570677737154596765119190794137963048576867811437317427721137290156396761209571204052682713301439135099051199869985908699159478561075092785398440871416101514657589713793021482303763021888603773884480149050150692706132394488227600984157944864515099621491762684026597385439980653599815424790001883376655065244164178049034321087499872742643125452024679134183821918766930536467863375156155068057843884049581430980312093141344007789425078077188291708005141947603385235509951092539000274144960550001503795662390491142529896962258005685286740069713762106993526702161407452602116885886790160894007299073280380092078953619982150543477491894231418236238261963243557921993031500332736573133709164254627440021618088034021405372379008902949471851223766793942131085235741568077190864039085792361652030351931227090906947451233953271960118849381601546334919209592329662729618217722475746454454857637777782384685324097974226422891255603572363741607458437865610568435268392990504757251115354563660358543772357178603340305615519483087668466827428243460236695513107146988338883351318633720244598886906739891724466605476976599578761321825992035440606246867912512421804962197166292531364178005904762234616953572771103022554807805209890899094329109864799112597719722792583584636993168695200102734879227338146623766092897458297681315412727906440589460624192847793739149208314313783866909624041190598580842464793092386071807208719194674907081065949061855522522965380085065793355403542059693338047968248853167190520794593084562437083895922546798023040320352245470065499375404691100490571442466541769327515798030890701054405832611635401091324060401434185482371230817348197474099263632451750206526456039237686931420079022143264073195346718605352897124461254415916769850491178122250639855219521390500621336288294806332195731396836317152930452537019952110246978019980737087472787202054725879292024085465187919864779321074859109491187801347181633869514107985093941695501566072712811196572476172018096989057322192090160284234581970614071138212976986795227956543549667985880956370246052626755483512250366362310926219400885370612527976891028251646892260913754592615031408132688498323357474997204072900031284537436679495862387950835317492018578259365852287823687463745411943598022216712970857194987051016660170318928658109092563417340791594957302962456330560242400295574966274694699106510594443457707428894313699003761524948415459871444509829118350379863673534087957640102213425486709861440407801598784539673981922663606498760763319805941646976870429697388273132496228244447345729525907615830095863377162842580107877034415066698212529019369769259482661897890192093412665876659736367772372408588407193590161555543684619669449198011409856880438240904568124982833632316921057443193701208155337797348467574886361921528299023363681344488118088527027639169053180863674159695967505727337366427758832442894884433116734551258131608699571427549440172052899400068562287603220277278883000205244834499138855597764290319694150780521258130547422495984688975646450751704574338554397698)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29517817253581004345856,360275537912893099765469697,442485446296811935570006530,336094070185619924984599043,355439244482730615270085124,406213243949297436000260613,297422908529495076428681734,297423793973223807016079880,1257898213499540007081870234121,3763491271455481050856539722250,3723878398533908730530352501259,454574852247050402700890638,493256788495342665231176207,493257378863210619048628752,115168219669,4248757717651027156438692467223,4129915473879630650048376541721,113023029786,4169464264581917168233097630236,105504936477,475123491568991181428036127,484794898125908214825685537,489619974782594029768020515,109798986276,20122468014151936081507554158219813,20122468014151936081489961972175398,20122468014151936081459175646597671,20122468014151936081525146344264232,20122468014151936081481165879153194,20122468014151936135579336988987947,20122468014151936081430588344275502,30255578934535570723375,34682797512225863111216,4863988760683450931,4863953572553265718,4863988756925354553,2456283415830078035384172581436,2456283415829825833805039833663,309522645737428285192540737,3842686782198348028180892357189,24795342688717003559503,166173459780896683451945461498086232656,20122428395234385375096270260834897,3819512132756705875,1350393311418176458474602091609084850377305,3763492480381300689674971222618,164843826067598679122281918687669424732,25962752021863400147115333083206237,1881891329073773311748234580578,20690543879167300253485960204685924,295012731564508993519981158,85080896313483610685307660605617279595,85080896313483610685307660606423372396,411048357058066173695496814,218840368692951995351569008,2535592586705838537851002163829,24339961177118137820708011818652280,71783180135054858235495241966531973757,2416745504574418062178744144510,2416730997464582686614689026687,304682365432396758633714304,309520579431733082278367874,279289906678997778231399044,299849025048558531348533894,164842446725086674411877796283032572551,3921925832277013384419533460111,36306615475246240862865,37783490024808610927251,122302606976214152304122268360259015317,3723985993964926174641591161494,3109858921414632362678089487001,365107256982870868519883419,2228552016921805903403476980385,164842446725083040845836973892135850658,309522645467177120492655268,309522645611320900167078565,25475914766627096899847911732515494,2337507670653596706381431476904,295010370201160965587341993,276877220776704463463420588,20122596786517113258000764537803445,20122596738152257954942255829390008,90623361017111914088738735425026945621533988262585,2535592586705766480249178591936,3109856503562993133419739550405,27156489905753658495688,2535609509748473419229479867085,742386573987398694950109688003015666931263640824484560,259947093583189105867264723,309518217906306064357266134,461828554846816746537980632,93547434918128627939522857880762343059373552341723,29856974740725743986936139279143644,3109856503120091105275994411744,35421784130496021435106,29856964820279730287453196324999908,24339961175909212001093382643946213,25385746407323602490088,3892234614885201898028365320938,164842446725083047191697094626479215340,3423140386208715502,32617194547928806298351,90624119335035379294883570360793624083423909679860,10304672454430092956116870290117365,164842933522719360188583509019435242230,73112570400034631188710815706995167992,17525824341162468728607610947965691,222466703393909317098967805,696982703330798934589699265315005591982846,32617663014660034663167,2535592586410672580881959850752,3763492480381408725489834431234,24339485792427016597706669793252100,3525804365175551058874964513543,36602664199304428950282,2386991415807583766335438623500,696981374102783336583550101968689448751888,24794856244963681538833,168832077833669310756872181260469703442,25962752060549764298615998326018836,164837902861140918126701369600518165270,2387032521352044518912463147799,270830670784978366701146906,36306507388855183971100,297428369414349415783273246,2436557382677474330519436202783,3819512132757787424,766340586849309722739351841166475472573457758664037157,168832077982235416459146789351497437992,209168962189961583211582250,257528356446190115056554800,33797732162838648165173,37783490022612004639544,67797524626382444011397843746247807802,3367337155682124784364033807164,168167464004153623715002392691575919422,1990845768713719373350840832833,17931749874120247487606912100471620,93547390327539895908279510296628480561075934335813,1393961418734152295095727550549525165544270,281709381649664939238495058,149555675508627120747522684244203803477,33060384707474399073112,3763492480380742148762907874137,4090301392622498481252409873251,33797822254624552358761,276871759909884328860095338,36602663981589582615404,2297888753102746234897924625263,36602375751210209678193,37488324131594596029301,20121962887462487370375368569131895,35421856282648058958712,164837902861130037056455074989563745145,442483380261466868974719866,276876482798848542256010107,1350404610748626053390342127499268025258876,2535609513881102575493447619453,309522645521233511772427134,459410555597559907776631679,499298908349725261288805248,305891440501511969968034689,3525793483957514632296224035714,2812711000024906160495431029635,3783298311641415384663353430916,2812711000024906160493820416901,2990941722028486155076035449734,8600633083084024112648552952435591,10304702164991035805239073043878792,29856964834787577992600490628912009,90623851769654457941133616924362746944506136302474,85080896363065285472934564519535350667,85080734083947566003203784101304636300,70456386216586847059251190246918001549,14274186705065594804948363146619334659224277902,109617440305272269612466644128948348147298585482127,128617809089700860333219428829049656055407378109332,1017711554404873293105251045721857102048736365873599381,168167463964529871051313324453592339351,2228535090779325331316591235993,2228535088418015971499210838939,37488324114002409984955,2080014525801965732132583763304575209903036,37488252056408372057021,2416730997464690779602815685566,35420847467519326852032,3783299521305050677263940293569,742386573987594714211402323535313014438361099851830211,90623137862657282226720043982204084457607667651525,19797890041790804217986280237175752,296213834703536110908838858,90623985530554218820016985301887426614138031084493,1822466577016127052733388952526,285340734711847580704871375,299849025319003227543573456,309522645611292308568740817,2436525943521749829174854390738,276871169560024181851689939,24339485790008722218605243905119188,305885979580635433348994005,2386996251363792715008245797846,275666375576769522827924440,36601582976923270943706,299838396859524362634793947,36601583203424814273501,37488252021223999968226,25680894486230087537639,35420775183421597586409,35420883496316345816045,2971186667866800910915966473200,309522350535468914121020402,459410260377623521054331892,36601366804141156176886,742363914511835708088555246896855266844976020501697528,28558900518836120726630940724335610,36601366995458328400895]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 55765521416125285348949287162352754087523817254123123810668170938289930967850368527252888602540287405711042071494480219342381329453171392922523738727217210452293985536724341595575085869127588454429536944972202692223346478953061508545335991510000997162686121812083355281735425898955111923436816637665016557650730355479066578813638276135042434202014340228888457264016688631752797928000619709620777620700101458131259252621086878251950576737589985736721446997763387417043399564025823564817666795547000687834142248192395301804776266044563677596053558957229635704653392340688973169497230816534738927885583867074726079302810591256073579660362625459821376899270047835643454236174241661178023041159581161990845922164196392868137192123334728371208120084390743781249048361004524462121520972836645638189100961603533881017667766542130368795077937874384456753144757587450665658922135029722192660323624119457894457428231122802394439598720525267209717816158838922531847877404057588919218215564742343919514668166057560006125947057655525380681214716954688617811356143351998678133897464331996110557748627856054633204169441904795072249495938953076124758928953450578376294628816609288688999902326268736691195957320827271509659762284184061989441885013943912051628754889709198863695377974754990312710245922876492140051336938304862775062505161349188136805893184095395900167683578119496333286113066878612797260597576639804174197365026007866479286075319464365898966379893943258794254689662186145608172094501454503381484028721545433982749243150096729301353579863566555724134584576368131128391468256677915099765896064374225535099011745825351637059968678881784399516668487934709365137517939728107159920390057753669007873771119447422095813513549680472114983877433479259230021277957047715692091898150279471926778550954832850115721231856956749622781054141188742738021152164602989216179792495058163980730654619206912431818530299558291110076103726291426794561696604346889892233192037617569956197735251816134304477746097625187517162217888992658773221267608745326348682114134153600514925689903664386244752326732053337596634151287953637433035090491090682551574797747339597796542161428557550424271918656976799385889991096782186327892432954895782122105110451669590354169745720193564599102518675857950837111872983212430987697964025299375543688101270456084204137037224749981381955551516780811837759155017488568789230443560646460281577037917498038367970338176324384058455942297337406010491753770985365792246916305790443639683357662747849291343022811218691189283019464605971745453768914929878687627723404759311468461110015449082766634708798890410875025845835893046260860114816793168767789658206069159481188545446987849769611060333265354881593093484147554620456679949830107883636249799871886333491629539188862802454370234110591430259543387536315781067368847093350746178711407222503176140534807954184257279263084631396168894445096989188742061494904657790112265506091035089918204372628976278879625152284807109286992136130746152143419606578243320696329466105779250264865187662496243682470010491925650421421467666715427308977976881434874379652391875071809835428383167919890017270192650586406188707767720748871519440449760286620312527068351221077259993237868555000877824981554354827582967415549819817563870698007974759482351218566245978965340811584887463476781626562924437574566752942506113255142215165869985381802937017458434274443088338179122065773967282082162367000834575742714667427510022216346004593974683652498702518255393837335354350763458185891419352059900027179986529374418395054949279196795421629965604405690435787966240507315689922804681621604716693213114337613357474770890449764505077020414507509237112402210843787455825631572039163907670153310595230745066717575552679638895499634889314240675583753317422267924576967480487389060097648021177964269619968325719865417923289345245160843005197397293361137099668270665356830352253429055570445122)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [24795018356958080570369,90620595142064786050623664195622097137181120402437,309522645737417289002292230,29856974723799454220597860818654218,742363915403930858885265838833261023636387274495824909,2226972647032719765941790689390284752753680,1812555803146926324958976578577,3783299521305122741461758972947,2535592586705838537842411213844,19797969284462789789188843414656022,23204007592449162097017086804530199,3109849250008075445639591138328,1109328481019049873395005068319,305892768721132859352683553,168167463934814474847907520142529827875,93547434918139263386279975907345712119906534462500,284124281611710407660213287,90620595120300673165619267775051534187897162961967,258554966994362961127004896003488879664,266530334969072456364427738365170947121,269188790960642288110235352485731636274,271182632954369232748928459425242190899,263207264979659737511505617063560123444,266530334969122027193765134714260984885,258554966994412531956342292352578917430,261213422985982363702149906473139606583,271847246952212119856042966606292325432,263871878977502624618620124244610257977,2156193914713402293555151803332076127032378,2139860361101355709679010170781453243028539,90620595142081403104590513349710448846447661159484,90620595142089379446219934742211127200163601519678,559521368688247408253027201810409810866717237464728669808993899583,295009779797226828402889794,302266581756288501004997701,299840317266700586930934864,3367337155829698736953710187604,20528254819238495901234609289729114,11062084367929858777415834149134567478571537519,33059159596418252838001,664292329748109851069134687919590429299826,1822468994720084232015351911540,4040782583748739252703300097142,28558900518836120564490359022720120,11419359170842596968321408314909597007880164475,309522350427382523064325251,37193104151254522696839,90621398388192925745930214069278339943533170824329,3763492480381300654490329715850,270824177188735873677431947,1208826539343171935518875293334841816454285,90621398388188272717748467041873974571663740540046,696981371100481599439300342064004983592079,37193103907133142897809,3763492480381408787072150279314,263871878977502624914182433157448602773,90621576712478105298880398604070535272586012300444,2525697520754500281352064898206,304674101705382887438455968,1742405240112920153143686911639165210727586,209168962190062738281338025,307103759549054094099125424,77467348352631026501563539960373826820745565476022,297422908529473087269967097,20121943073168304481256468979160318,3424327943697540915531035351876499818092500209849044516806349124703509,31436548934595548845345,30992789678531565876379096182625573,90623361082446128537618345158953175250695519769895,36601366958074933056808,37486918606071883732266,4107749086650340652,2456276161389500435099696272736,6081576916480228851567808493096102306189473352648879936872,304685907909820437703202154,49820989309447891463445255291459544159330364339964244346705260,6081576918673551830447972358019766818981043477195013395821,93547167243827437727618793150257663786278787650970,33945143970446965904795,164844231190848557531694603176741836189,272039745962226158515557792,256317954652655673729914274,297423793973223808626890147,72450228210301701258760147431847204261,760352083578130446140505861187741963789274091978790321,31436512846421143688626,305885979580635435764913588,309522645737428272843036085,34831578539479455077814,272037974948632716422616503,272037974534283957713114552,259946208121448173377918393,20528254819238495901234609289729466,285340291827831633759868347,11062481905475397598823231647585125255462983100,2535607094258377719380438390205,11062498233710231789552854651109302789331523006,10385831759876785952599403114960319,90623361082470057887134072697034082377027053983168,3783299521305104720459468740033,90620595033183069835028716662213777691037111817666,253908023169185266345754480522927445443,8337518106225660974261054536007331255384515548503467038148,5149929080849148365526095408573381544856326879904481979621330471032261,41634677273697887198195913275759556429386360784522157180130740690980378054,164844068971185809575949916491965306311,90621487553060765545331412247345069522095963936204,5149866562522605894808111790424899906361980267050694430933164512974289,9343050673605217109264567979403348824337679015213107713511,90623539374072177937944705635296933469623085209069,49820989348374257269004570120636240639176616762162952730875388,27389162863403987343493564215086620142984628435819493325883178546896868863]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 107443444579981234883075592937398921486764692420832537563377237135194343942124155158583667101071387844870890327691408445988701462526361562118493579958056113523812100263464927075301937068072948096934582325126999681042183233838778779768066153468397603455749634761379954356190520896410233429919357623502996282429729834796438872847034444583699704907101215662521121422818589505343337124014487169138255493043496827475589343543407213750409200524574887862972738906854880378306301060128003860815549378583919154298853226033724566649453727587966857083335118505050888376159264094156680888480569337973361841842955278425890264967155239390153540574344823332376456840934368088556115614750226507690704846470894021127208121535597318244336232549281658993584295299726591479717938889794722000186021597806783105527395288605572548372852304630034158239119730548669182579041085676878677273541640364063090493487870127152121347003549202583889635784582267928960151072594061970688678615943904804233450847033030462302632753032463792642186895701290704300865657988381839638217770264002344062951456150917509056302403747062628330814941731069708213627096328322683348620217767661902869915778041426668247909678430231925187705250370623281960903863449143704098629131910964808670542590739158694238563567396435048749753707231494149179890479078310679283751198073542525362776487358182251791231488858819181456892123910579688350942869829617194481909689327248994257451305921336634720784166797303395428337308033250263548970315639010655989158356536365064407831370134040451851149908864836220540334766872682410986241212661878869614857130667890269251024482630955810079120020097264150917703907469279942858076330075258425884599460235294960060580920248884747961897541998742211859328721633425480949477242339373767685479317025133659282019842728691185596910410627017047836216691984678554957899360259497579598442009014439198371455450290432704284055915011326937245274374069254310329998054845937957147808175451706551791029416497592158510521771784625263631546396032197596776548620818790328613687864648478875397185521339328340767581722948703156125633108864089057427592628491589134551845911530911363975188473048984027709654418464466386320876197065259356563578634530923083705095493273170231736440147753964580843861131416750009871052198564663705182327134922469615902596787331889684006993518087157193582460680723848684790584596195178559425536552769459859466690943797673419935507139164645021211762252133071245340112836098361880879977508160906013496904120355385903856604331047145592717399420633451398727091169129773202955695878070203293314728056227095820140607775531712050341373971673845433979454961371058047565760977278861979183493652706800167931356001603805874232076698069121438242029246407817611962501291785900232938778313499828258117392499211436888057540628815185310885768274259648791290772269722241072751548549560600285525093216378607258629358373365773990883111169670654567240500697148259407483655419711985284462877673457858102850304997641712243094723174152536536914399546246084458218515042442178021544385392020990472054033135809457228228632172608244561878409771282740428775864943189339619845782598224307241959420321853361659688514608528178013314978754998734523475368718206780937274254086653373779363194693376921937135841994620278301478261901736304525443927779625127470846465651713976770071110537181397054)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [4468072241212069548,2476177510334555939558418126509,20690514090020866305029631798711982,35420775357148730791601,19797979183146072394007623774639856,309522350427358332196886258,3109852884902137712962876282611,766338391920551941769971861868664428913291764408686325,276871759909884330202273527,2535573241235889101223127455482,742386573987491252418526171254015622303381178663343867,1633520203991243121337608804042063056115458,251482546468226288100480778,20122418451814796624199063640512273,3451281306940317921990052265636054062358006666411318829974226729867033,70455412472758985807693058785398691610,212686865177167964631703054570679605019,299846662856438196119312157,151546921076557315087465407751392007968,264781025523790604961158946,122303661740750168514241605513676724003,1043085770860426616543679233177883061808064955269205494056086613075487868882889936437334939431,2519907276902353659116460349481428510767843191667783231398211422163924437535692590,299847253152257350917986119,41525651381024329311330932550466047463062779987454954049887625102355535753,2535592586410618588272555956107,742363914690241672335256243418103235963875675986859918,766338391920551941769566124541277214706058859153102737,246085578023610944246593790168787798456433493970390626335807004197902887360406,6081445189142459779770419146081101709016267722458606540696,4119779074992095181680276398149524406919595178244514781093,3783299521305122776650426029991,33507798548936882687172607150036910,2080014525801965701908995551081076813109168,90623361017111915143572591246700660048845826987955,23041778061239888141703923252991925,760352082819850664211757274694100424609912688499005371,3451281306738249183966232390108781038467823845081286420815988002822114,418007978524262110750849494740142950272864393902101605267993958397,11329726018628033899983434264952158483563943935]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5376945475429565692128637011041439283973108640723277631347527219922646733221617743686339442029398162375391068143283219107341959020094020874043776626539746133381272953862492511027337276110175151567095247954655118282831969627708071944348722816778993681473673667069299584476491309931522908014929435022278587335896825296966893986425162836021639140202943332633710105997038382634619312878366598415322511990333626380162903916194204726718274785116852188167889875442862956424325480944702443918225088205778199783918711670560488376563393062000485252837073468186002865469838122625806566586741515700701118261177711438472386041232023264546245586405801014701938638934873068700307957140702694046864294922103946413062391107623328950311114261252698173315757199721948099979143828861907685170192772752096181909721596143829914224401073344033703906338152660141092130870337746375304604857873987058522776841441091090740796269763462534674929520780170240790816475459987902597709768923701880136401897497149316642692297454226483193315314252391751311099445053914856394971401460928866804467310113047694939181175049805206780541086843508301145087875187867645782353962195577278318689711627120717727707835268132886333522487971377876491863277397770701361100385074418316189924214633989023046540106766982231958183979730555150779626439883492263527158963046575674286301683001560578349173211939876490290383806952038005396465168482870970795273094712058853239917562831313560758538397344970725029582735387411175676876322941004935400856201235532947826966041040836224623495211065686202753004435249142424292404702723716515260325077671397769531880142810172594402049212726872739851312920807212300702767832790223025481951519946393196381987165596831297522981997556386165690690594855568208302782434559953185734909347254643453780682567453981984378403956551905120777597463754495621951066897958618896859958097360442208282770380062408165838892403431412853545356693403540249234492364849363407847679602680473403980731052041455798731109022507251754425736237892019367130035313326899086888455839329121277903546696943562682043726362220315960882126309175152485952953537194467019125442695536951760886725402036966835070958051337181295534024057824089755080823013602334448960408932774466708274886214867295292123480031075275896297199144210038464503203648329901482321109768216838874918623457598664803891371226238254377152773162032824842134765444900506186670133095386954280517176713413418395333330725520840649774369560101223289283629479534778567612279404161874424002380597491667105827058788756249674455878269179202726366413048323050448469405322806669807155104541674832901648954198620291387078308039088188132048258172304012317439043069484787788324171573527637545998553264492413292767367395861511079852329647258616602300418949466569748932489264293536285084413222570803805952405312925914614567609664276913370828160983264859105172625687513230905554066362202447601428209185173009057007521876758239062577612669122333396159569535984747826787780576)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [766338394239840333447551428680729833428827658085374064,664272391165903886100738620193052010518651,302266581756288502347176060,11062422007134537323565925331406226029530617986,224365726517125892355336260704737330348225373326279224200378841072420149139619,36601366834929630746790,36601366804141156047016,299839284158740540429899946,383170292398632716459121155252800388448912108666689721,421298987246627575127960396899362905005632648132698449637815523732,222469359995293901565761971,8544983081309381131625354221841856992084703095957495162767451545143954250831275236814862221744591,231611567623959874747720298574671326476191726286658800424708953392357334489599]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10049543782142561335198772193089687371433394976154847685742792632607784602068339891201517583939147784388504782812069177249401856163425531004537454985642309688997306599296842139606109682814847809308295619827107191265457217280733462944562234079748073648985441618478585144835383197523559138634336199394245908478007086651964351290667692489929514164369383571979650315633912659576898552746482559507519098279522780594746470582691340943913009633566198407891489163278045760014227835517373978260394081647472335222962419183217251152615570619909928269610366408617064152159688960337197452510415851989724216899416092750513362136805009846757598517363183409232621659025389371255669641824252406758250273257896115376590626648687813139064340624823183226702408796289164940003469012421171871565357189262951527664711556511107782264874293827477266127761261656311847520156811046836081450740335052679445108072647442312869305417448274560259907796634174448002221946733481308696481000398460535360096083095937438018135259533165587692447044542295936401946829469077007216753750265390474251233133598025507486570566553085769081965844440056065726476324738297871052617713678550504684332711066211342317347414183386364978369961703640246256584483270850123092817371251271174203798079436108352489230416980005297037515844002537776139689771940289504618164558537740373292746713915238289400144338160031254818108284499925292235361509928938269345884925162374209079175432919741194414825749052926070498344741612575733654594788780142602850539555169019686031583978023747179181884233212982644999849550996663930696718772020189401961447062857939045515478191816540166177139409090173655360214416292635338354973167919131078968369040805812980702395736091758584536584394971165273953469259922040561910762634046677370824840697272336638818432896191125461219894587270845475766681194138393000158084406469820052593323983210897416533803810957291587506762697877901130638118753351180659176912558937644654816075315966759936398169496993699200350472147765190772724721201967717889502598211838577828940651898142016228143669267616310935608831712767109352603313474062558456869046358742791977691760764052513226903711892097720576551042835175650807305452400769956992307656721332799557409278645733908083743002561486726705864119638047608517504037744567721698182960681503488676387383359293874929727198365238293879830841792438276637178512922202282843279987041413298756863180186539561578427060289278698625905644861818242941848230338057957850169347680331548493268287869314768134469976633470426747616336027403641172685376118328729134477249080307277415278660957266057938511869310139526577034665662278108935873935822788071637667899114122277528445669958995273049731639544851146678615717696030953012316561303303688220482875525835352281723048876467805669944886766246822077)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [61149518437970387446862592061469235905,766338392098968794388611607093300879254584953511254725,2297888753102746234881818401479,168167464004153623715002333317948021449,25475964284228668315058909844970186,37192959791947214527180,2139382854588404916955612617421,297423793991242609478179534,114733454310287781233566183637665365503833002547970,309522645683385077314591542,31731822944967077960594,379619974628471217819818902,51428270740465648124628038148337176715013782521836012624059317,3451292827280294363063108165825358937208012675548402022454356445273015,11374730443894014119957743158789136861569522648,28272990837784340487953085452974166653219402100199013830683594714040409068,1897368297006398504178646999808484737993774821613554941784571087693072549393898495]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 392461353699257800101922136385316346420541929894739556231999144128892685936302416269283266658993608655839331054689733547815284343630326743209554392876605506248019962948790619317659357304805695200851308329895072905404322757918779686975257580283297023177541073641433745042558585517760226196193096745307146573006824948200709570772432072283558432445723244834408840184153044893366916127653834861092730738401204199201452897278178844506496188135305355258829886633033632138903837716978437325119797977802487731908659497370177053328453581353029861007128763318183938017540600890139283976994109231445368506980430699012040719372108796819929681330814953070850579535026589617834806593662475674885458341493048929037360458687170551042809806670515478240159871975366163665624973517402165865610309317105147315001124744982838989258243325609120292981545483626419979931532630293879818264200191359671286655411453199862140225276510486934473115706033287997443506816906679953318847796115370356674016546779667763942191472815098562455589677369677302036180744529506212582390467166612735946709119911482000576198338543899256785591300876847982395870553456206955253967353122336392550401368536620628088688198067450220867946240678731515979121085877479736285179453829010601533466977183742880931801730645545161308768030465897233607330576186845723229368438479600725171098119300540190235083570521315186424134778981769315206964480121856816734184164970897640304676301957891978366395520930709980152854682808283807270540201696685185405412819276848934860169182041053889447526175885421397534333810285983631027170546105316686317891178247098790288403344911133785926167167960430323987740739455970193212745685390103960736161809921373803546716805693339584849290540372612193938370336001068390602851502176843713638379775021732405268214664026583078512362223791258438888960480481263998592669967063085207117753311002258704145501355204530251048137498180897988053058626997524716255261217255615949866340563350807624683038050914778516439004791674886003194905301191025417467232810377016535048465433170390767990000860788610282904987129514797375010829020596113666506742950710993016250168985821830296773583936691858837406966372316497292144078764784456240119667459530917057234573157368979232907645353892124066187970925606888441448093746685652349485074824690712780193355228059187347182520404766754199770408438681176348268415389984291894761923647193555264870451015807352312632750901085378120224890261216485657050585995345143681037523738106927839586752973953464894932853099771743245668007427947996239508842148988706805698418201888485706601019161831107178469281299891912708793990425369517377560551709293532630990674473693242100530822136556426990882407806278166134925967605948397091276050985527646550334375817041404592122588908185957577907506366374439739400516395986873375487916286543833606370129981314849827482728025973528223300)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304674101200849982505524289,6277865080623248062088383563029440516969455874247559650378,20284846164661863190820631143324747,252571494337839955330280902384207961164,23285474029140240721545706242743376,3109856503562993133414639049824,379621450331966111025306726,3109858921119466405711731137657,252563705030938630862013134181615639680,277154422952923298767151708064971562115,20122418451814796624020940608904325,20121943067123232084686678741359750,275659882268902548737268872,20121943067123232625118634025819274,20528254819238495810936115199089805,20122180751607823542762853920808078,20528254819238495810936115199089807,32535441280404352583548307905846418,164842851977082317497770218689328979098,1377627860821630718192233432305112079277211,11062084367927830328445271508254650529440996509,20528254819238495810936115199089823,32210922726745925892844535297481888,1350392645830226741259223456752038799875235,11062084367929858757595494155762973851822136486,32210922726751386615512102189440167,32129793088337370301693062020897961,31561885619435123529822538984889515,263207264979663365912494088028234882221,261213422986005335654176017648519650478,1350352095694562836620543720159514634362031,11062084367929858648647097520988955777010408624,1350352095694681695792375986632243782917297,11062084354636118357306476166954388931265830067,64484470471095013716868780717720304017342883799997302409141431,25680894312502955252923,64475022336393367392896024818330770622,299844891968980731723291843,24339961233939865276169993921371332,297422908529495077502524621,270824178864266266725850320,24339891873029890508270741239012562,19797771156020980372297468034063572,379611415068972046080711897,309522350535453520957971674,2456349906750282947375417564379,4090307440055771812398194138332,742363916206844805630271092231033671531921078009634014,34387865828215995047135,90624074646413420061751913407452315368567416331489,1377627864148351976211537765835955863592165,31731660751601301822698,21988588286511535089719436377890027,85745509786488281267997203489847024882,2456351122465134933456050756853,24795018251400669207799,2456371672137726801121889787129,2456355958758781259925493161215,20121943067123232318873859364625666,212686865177129276496447943445840829702,20528254878482650274818496892017931,4248757717651027156439497776396,200722352643885458023158853704145476882,516738250197952924031936056262761920213246636079424260882419227923,3644650234838872595242509933845,1350352095694592558061818945817777739046168,421298986461989858204625355871050190701645195612226928829306674461,49819199103212836843944038655218410618319917137011553012948254,71783180135056067456534819369097534752,22637625393822337416662049278270761,11062498237699376268865066938613829722823236906,2525697530199809727634868051243,20122368984994455366833432906472750,164842933522719366977255585903634324786,20609384499969638250020947569188149,297423793991242603572075830,299849024039714815314009403,11285527463102893740961860483082457539986365759,164842852026610801320113610522401480004,11419359169512233048638203088725899174366453064,3763492480381408793662777597263,2505894116496348497307720523088,408118879053519581350790546188439693539891479555817110833986444639,2535609512110035013623421836642,742385843236737921182733052068384576554788939413986662,11062394781224466418556299536767672683802795369,11062258648336925346867434250208183713886149997,164838957605869893413286885348668644719,299838398534881017276079475,20122378871588922731454130525347190,1393966072005881391929692278925793968299383,232139881090491981160160632,1393961418490832729886272065070669001170297,20121903453039023095163719742004602,20690514157721745383156419949010299,20690514157730599820311800533785980,20528254878483534817690964174085501,20528254878482649373975426115607936,20122517552300966785447587477233025,20122378871588332435643771819695491,20122378871583462080877146779983236,20122497742847504094521979739872645,20121903461504898627954193576271238,1377627864391780521250732064594859602517383,1393966071600064835175465206318356286446984,1393961417760418328441205618928398590844297,37488251812312495725962,11419359169512314009868410449870751397664562571,25680894418060366617996,36602447894566155885965,299848877636891670451101070,11419331940276901653855338130092130333630012815,1393966072005881336312463748786316493233552,11419331931635621369354265920865221577369492881,11062509124076580587934773787427167606962691474,11419331931635540388268654995267375460448509331,11419331940276901653863804005624920807464279444,168167463964516565487735148362394803605,20122497724707565259336692614438294,37193103907133142900120,11062394751313185501378278601887942347614625178,11419331936288812018316983353505020681597525403,766340221474003839176560803173019325677981287323573660,11419359170842597047532646605569127925732384157,11419370058547244252830062757424321546550025630,20122458123931281553657614651137440,308308849310788272138165665,1393966071762492479104019020972864655105443,766338394418518554164009015684744296470929057177705892,11419359170842597047538686807448623381313527206,93547390327542555013526098747082702399949147774376,1393966071600213400069880369955404957654441,20528254878473646354034751044361642,766340952447851736678894389715699696380424466512780721,11419370061872180323065495411847341080892448182,295011108070923909943041463,11151723003210878192460955845519397096330665401,297422760919493896913395131,766338392098968794388611607089660672457964609082400189,322081425908241800917982906479336608206803695171800865541493077117341923188168,1897361958441785164376354791627806823045000042165856679854611919113804092613238240,14453018960482900526773358243533334848896978406504783261642641301872954567244417604580499363175935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 290229776056282821066365737805927423046166981891673553690820490475010573409456982157519211919350361952649141049619443099303269678302275310900221360992394050676849604813418765456576253300271139802163359286405974204117701589301831693982706409843809992737745696779423333435649766935033442650275033946465597416236948852221115372819343667480091439933916050248613663799022671256868515291642915650191885368388408049944027099196970824717049818506886275495828257228839250004312404320544664546796487492470032955711553649515289174369934612925318547433845266974254335235815984462833328993990724349573438526302214629966736571919643911483673263115069125451931722471203559343273676833785080019836561291606548468728287337309602389906147016994064666258616801386008038279743868271995246221003417954307886033353290799117260437045378653041389575907165113386937048327639933997879469361007375749643676861681961332738289672099408848460004715590493895397181160014370340692167319544331606312918400349908563530176129877743194947249726472438576607749143773967470339551006746843245498045583759122636827125095825772449418529958766397911059917058990933740522906027645131690370594023501507005663391189635622235406426603444548743305280988522986006081241197120032795295823029902026920149315992639222998388653191620199689297991799205025348762645060161069950162397275650027838385959903980625304439695907683696605223261208056389641497964399411057785784225262144970960875913841963457041959970673986420220942016147352310735112815277203228602145531572924337589391154755582921558304279774408541365757055267694028092359867978193114166657861825592493424628772959587151600914043461011299877214007109455272148767665273135044945070312249215834859915575676890057823726629647160232408031792553654267416987032775462453960874257271362133476546959811353340468033128098477439298977143930100775284340243089289146138333415814722172087377325842580521989655198537425078047236658397408372937526312953825532958380520819119806692610052818526531959510208376850787906976215969754492880034155749526744823135979945707622971115908550750134412449526386814619840207222837925434430880905359492037903698095296985246231593735673888037165273275456295799355885788705550990478793460227672995142295807239336268403583269181606944606806765671806556409982218687287419587268261148033881075140017421836065264255616433126383833509572684388008729371455056507162047868395517525714084388489773110477008447450443589071895343188120345579876277151886301804916548685254013569531607352500215470781552243347624589419409514790531261544364977546893894964315288453433408683401790940756313791386700496521891624125855556051425139527464307992471463665979041244963202923970021779324766555394782722584599897652712300850226685947551580131375687128390591175852805964689851972765499578103436479911026326254497654212660746726719887717304434821157862845056486858989761218542600928120595782357399388511272881406637995947778479444776318556610409311422801105412623774440076714524622262319625712338404550462562733124329960568257791175392270824414427048821206941218159254743449877663529251103204682395158228871292396653587091706336428339726241403786923966430093228031458373443497907339097557898720459635464466216849450973770120404339904562167231239311955676591958118594476234458866825594704525439818727822990688837722746608901513548527819610167908693558770727371515857525466039951284555728113493858795753645270856466865988813944971335395069087893523029762327148736317534688460930948967062180965827740879304104567631712871738300493951966049163723357381513422799126584814571800077665426463571082238846492018803118210486304758813351084831437301163457000984153620041130956889338346302626537138029581)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [63078399682366204036818391446028333054445994676479650529680927,499305107032317927720132134,3109858921414632362676747083303,33832327020620519869034866661989928,493701186395387193945504628175393199299783334723300324061125680683,20121943067122789723301600003137068,1393964742372049245637700819371694028004913,11062509102805605924253266713841114802248523314,308309292014620640293985849,11419370058547244322215159512942024587233500758,336095398351193232072318551,30911659965154702896478035964239448,231612341010568680675418179885716507392327695093843632509168410274849929207387,51428098933348371362869299489002058189082485919238907266768531,11285527473073077423481749268930417212169952916,33502422112677936668318,2476177507677936498795610742431,93547390316652188827026560586178348932581625208489,11419359169512070828986329561840941321489784490,299847253152301326013734573,51428246220538455995078313216081938492582774184597031278780085,421300193038743829193928129634963714055913138381479859120522567350,6277844117574691423134994299114820621103460542722067046071,6277844108074752363631506772175282984833073886482291138232,6277844108074752363631506285278609044938489448497798880953,6277844118670817651133171487767584245640672807464016453306,421298987246732348354846379551966388411006144756850963849342262971,28272977357811208049685765763492557730799861948409795047366431134404484796,766338392098968794388611607089660672457964609082400446,28272990837784541036449545326653656068583560440403086630290324081762803391,51428099029142131921400272419015233277616863373999552215293633,231612340943076657716685004544805564001390544667816816293380344732989314834114,33352689628989100841803152617259443992733363852360877488646096699215748803,164839525661898850386798518013040926408,6277844108074752363631506853304921395012537004581003894546,299838398282679438142873365,6277856101157366717873472110297945627723470835075077021578,6277844119766943879131348676489687019635275695740089704346,127330170330367305167250463026624188879542567405839956403409873515389181976063232344760237,70000501422468747694207074310614452301430847991738535407628503861264974788455586136499261764880867254,1897366487754734492651958086894593656560339357559409258494438580835562439830314956,742391689243298133830147336838548040706029766951346130,231612120087279134088595792239736509450252085670573007118274139257056519823322,8544979007237489222930919717301600310366478655659035392652904384654256693088496813803310682775527,1361294311104153388129585690113999487410152,3451281297096620918412290469182711282217311407414396867208253289406444,259946208121441573086732270,51428221700621859217126900739103199433364053269125083663474681,1419778164977020349103226626760549357117873499268691365943827479577083852877718991448065856647032002042837055619688690330077773078527]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 62232466634959122111430218149009531012058657969046243846334501834943933362552645336838009732738059981162367644309107495195122236932292911484555236119601309956910210374155586733287081086208814626702077342405588635180759606354008955405110341011901973007861312993847719925534355008728501774509121390639930632088495227642329612798259698220139055198983689738718816764930235915572832919857872328174768444358584849522632602506639922871842736421624046744418504821818199510426643209622043119796575240495008187217853039785281263572347319896072962222639911547206843336601336089712818324160788553593622454255886972114081039795891745685050559575625040122317470997531641947803198010201771542662950563317549402943557313046291985662188540827835048401736267220064634514773318990808033733483883729693593958460211871372494362229325525580489277710713475974017050982638647941947089145114816562553131167121107354593616780609577768475603869849968410557209053461408303646761081741597995917903573502349119704343574046441657216372433077387060620424914720969290107425952232366485918324044509425233780707989836943256005963016018064193269496138249763122773255289535955006818333032273869118932266812907554598009860324639797014210254168642398770958455595236675804340529917042039770144656578641933534757606125291903090313380241535510716196773439934645339711084736933393480961065111662256571131771134620119010062645738062213113153148232322396389843211947622429296583392058272185549429935023209498261240113479928732811910364373895902632481230327065613286614339391779865712628347305616235679499540453249335891043124290903708547227393762750017054597966340817559560180895048286892196969807065371885664177956262258322035818684943024891832886576263830961541823204262306640346931023249421648434690645427879547780497603784052496703042958799668157977808012204780650716380074262204838543160634222879342626052916508860862145889338475381998262188111190812028553696938621898230399326474644369896285697793507582765039937798747600234955116694728620914421739368280700594478823353743619382405192396469759557861319939089990346646756637964236119568550152413906139534909307966584342022128324147932829916013519841890367629673415362943457176444476598348142291538440671466513080867247376740592671008741388974031511327426928978731943895077277726308017034879073810702278351545979282617027801610984153870336481925267364669574156886746582930290236383835661246841666466424127577737795266747862286056702983349184859528726361803208923756305776714513475153980491296954087127926927944776947954590688300017677371485072517352668191068847225117968033243900963629716932950165731770967462038155303123559710014592854032154657160744997134855882447363757822248709535779393098971415677597685497505463048092395172993263326928763166596030132335697089846544331451448110026367099547979268465026360476411326044358560082862050294151996348444366052488183489287935230649452001806888828529461545063512867150237074610590513872085476323181044077081558063175414451818768368733)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766338392098968794388611676428823411612412010434568406,3451281297096620918412290469182711277187224308107211186862741347279077,6277844108074752363631506285278558258100485402316124365105,20122012409899760857071385541648692,231611567192600728073285535942476896473100914292431779540460682616980424630783]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8246303297348175241274486011747957506028050530230976061432219034166574672686895043137873307282218667865828400934138139022397972789100000527134555544064541536711939681029621669166307580516143294817986393801426141137418785936088756391846344459479597984520781025844524748702143078640920539788251794949484418968349203823047866871052002247509742272690342496764413038638668979965331336581697500506562553025329445930938376417361864979084412116211481594200673219350112454533825248913859944657944986518827873013622751272637983719033004096585051358799805768242789242337698546901135559063702770299119449154673074087929576846116623767195554270217995307571756068188029366640715833438558577877576754502965495003925869006606237540356310835904292315080487887158298278141625708114013433582336793268883460039469345778394893910320501495504591325683438728820928536261844671575661292463885014576423341225934754374736525178174858317708196114171989640323528489048694481685854878896558326829414013672887346574883554187941158915177253489675240731092845335509635483957025179079589870467376494569213617619432385950247963835648866712549134980301272732677946286390892781926528922037122513543566235216196247525229816693308260020404622684898096902483912571408897847918766253925617599063063990434185425434524463802785698127540109131276854021877853508270319169817744770398106515379946578917012775807363631112798794775482025472515816316398065608445137872008121594842943138227017744345778129995815289554885992491733899117628637979032556475676200880104368119545561852195949858337942777775736921688658863126512974423556941799716712102824928211405879831986315882193307535076707708758155086059583310173851869852498878875371164937186620182517929736835370917100306913759216746094851371748176453394083238583954523758098778765977782398263076677637110064187910000363606842730472704381076480098776436037763944931812112550970123786810374829061209393622600243636806683293292103370572434471678532171505095398047877949439182403298860262881682707195323252870619688939998841044783339492453012556264490698658852499028520456657296051781380579739772781954150620540918312763896756212620215728896729288545213801439285826813565548120088094811082197161526474784058011630535674677505703683022014600537190468691533339745431115294752451497078044024806377688548376663164711716632054348669168407227372262214574058534709493020712561664375329880752566843265977254319283136105317271154669347243266307975920836593351449910092082557450603535210413523131759659127451887814639125799840532935624040665666906694236474707546801867352491255594947182807055034868606026371171534363621258418317418938335509003636901391426204766867496591386414182427823197093630875099308018574378536476843712343897356445809993872908)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93547167004268651658766065318562093805903882920686]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 239 s9 8704 (Replay.Compact.unpack 239 8704 38816287372831444992052299388705204201931923286492729103629941940293478585470384353961146354591456213558821238592875484207802149056768520312796239908041348983261843999951415714318367176264552276198620012059684541231811223215235794327277736575282732142232260815820544907168163422882273391186342227102405330214425036196486904265409888074895072498673193389695266122893599297504432022073965638833625383693711619231150452454573520545065429397448914179810555502773149964800178822101209545377008682558025402151901751359383444601684760436480151802694017758196320484646117719380166673943462250745494491760103054956502197870295571423740297992147700360700934962424376838476374073633825726593776905935309253393680125305586972081940498233598559682517351113370163761558534314516684397075895146834429333304676234638928690228513178379102057533098124298509558984844843008571409724114849399167539988948830091939068181084408721405145274352694340311664880647628177473076666024609289235196075972435533326896578727782619886201743773467583511168252519271326936457378457977202779663008480494426290995901790667915975374130942002091599000727516886193621815367504405216204937740383206009470177714228207942660592240616045378297858249141902431184268929560296085159782950577673774697566069)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724069815904550311743476283884737798516851856719858368512 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8942
  rw [show get s10 8942 = 116244402085899461818724069815904550311743476283884737798516851856719858368512 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012447.last (assign z) (Cert012447.linkRoots (h.model cut))
  have bit0 : assign z 91 = true := by
    have eq : assign z 91 = true ↔ Seen z 26 1 := cell (x:=26) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h0.mpr trivial)
  have bit1 : assign z 128 = false := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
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
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818724069815904550311743476283884737798516851856719858368512 : Nat).testBit i → i=29 ∨ i=57 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724069815904550311743476283884737798516851856719858368512 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724069815904550311743476283884737798516851856719858368512 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724069815904550311743476283884737798516851856719858368512 : Nat).testBit i.val → i.val=29 ∨ i.val=57 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
