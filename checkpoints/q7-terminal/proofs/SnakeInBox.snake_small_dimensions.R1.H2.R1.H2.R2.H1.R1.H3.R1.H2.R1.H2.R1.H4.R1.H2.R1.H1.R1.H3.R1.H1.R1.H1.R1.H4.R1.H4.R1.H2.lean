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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 2348851203) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 37935634227203) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 1105927) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 40134925950981)) (.fork (leaf 84122371432581) (leaf 110511187435657))) (.fork (.fork (leaf 7379454313395251101828) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41234571812867))))) (.fork (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42333143932933)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (leaf 112711552868493))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600842263877932630150) (leaf 18143082831885))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 83023128322179) (leaf 98416291111043)) (.fork (leaf 116008611373187) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 29139004465171)) (.fork (leaf 46731190509587) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 84023517546404981246148614) (leaf 100615582834835))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 118207768879251) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (leaf 88520954929301))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 119307817394325) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379)))) (.fork (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 8043618171440365453450))) (.fork (.fork (leaf 18143888236565) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 122606352326811) (leaf 122606218076303))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 35736342749213))) (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201)))) (.fork (.fork (.fork (leaf 53330676293663) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817))) (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 53330676293657) (leaf 53330676293649))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863905425))) (.fork (.fork (leaf 8265006124671624773776) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 87650737709102135901454371)))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 98417364983939)) (.fork (leaf 124805644050563) (leaf 94019452690563))) (.fork (.fork (leaf 124805778268291) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 24741763391523))))) (.fork (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 24741763391493))) (.fork (.fork (leaf 55528357437477) (leaf 55528894308389)) (.fork (leaf 55528088969221) (leaf 55528894341157)))) (.fork (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 88253503491431971867082756) (leaf 99517413499043))) (.fork (.fork (leaf 125905692565667) (leaf 125906229436579)) (.fork (leaf 99517413499013) (leaf 125906229502117))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))) (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))) (.fork (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 57728185999399) (leaf 31338833158153)) (.fork (leaf 89464347790445215167578120) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 61026049810447)))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 105015240155303) (leaf 131403519221927)) (.fork (leaf 105015105904807) (leaf 131403384971431))))) (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 8781505959783715651726)) (.fork (leaf 1450033) (leaf 26941189365801))) (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622121)))) (.fork (.fork (.fork (leaf 62125695688745) (leaf 35737416622097)) (.fork (leaf 62126769446959) (leaf 35737416605737))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (leaf 35737416572945))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929))) (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 132503030833297) (leaf 1466419)))) (.fork (.fork (.fork (leaf 63225878454323) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133602945179827))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93091568025196665124454420) (leaf 99517816152213))) (.fork (.fork (leaf 101716973625493) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 7010591510958326464662))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953542185))) (.fork (.fork (leaf 35737953542169) (leaf 31339638497305)) (.fork (leaf 35737953443865) (leaf 101717107974297)))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 136901614280857) (leaf 94902964506261946789871642))) (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 35738222026805))))) (.fork (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064504365))) (.fork (.fork (leaf 33539064504349) (leaf 68723570860085)) (.fork (leaf 33539064438813) (leaf 68723570860077)))) (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (leaf 68723570810925))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1564735) (.fork (leaf 35738356244527) (leaf 35738356244511))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (leaf 69823216607263))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))))) (.fork (.fork (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55531042021381)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377182341) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 5839069255) (.fork (leaf 6912811079) (leaf 4899528711))) (.fork (.fork (leaf 5839052807) (leaf 6912794631)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)))) (.fork (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 14430101703) (leaf 15503843527))) (.fork (.fork (leaf 15503909063) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 57729259987013)) (.fork (leaf 48933703852103) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 128106595147973) (leaf 128107132035271)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 128106595147913)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 13758980235))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698537163) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 44535388921925) (leaf 51132727140427)))) (.fork (.fork (.fork (leaf 44535388921869) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082829) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 43435743043599) (leaf 114912858300615)) (.fork (leaf 122609439695047) (leaf 131405532717255)))) (.fork (.fork (.fork (leaf 113813078204559) (leaf 1712209)) (.fork (leaf 53331750395977) (leaf 62128917192781))) (.fork (.fork (leaf 62127843418129) (leaf 62128917192777)) (.fork (leaf 53331750363153) (leaf 62127843385361))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553310987325458780586000) (leaf 132505178579089))) (.fork (.fork (leaf 63227757764691) (leaf 63228026200147)) (.fork (leaf 63227623530515) (leaf 63228026183699)))) (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 52232775721031) (leaf 119311441748167)))) (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 118211661586583))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 53332287332425))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 103972048137830297584074776) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733439179) (leaf 122610245066955)) (.fork (leaf 138003676356811) (leaf 122610245001371))) (.fork (.fork (leaf 1810525) (leaf 53332555816989)) (.fork (leaf 68725718605909) (leaf 68725987057749))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 68725718556701) (leaf 139103322218715)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 8265136760400524181660)) (.fork (leaf 9298167940976811344028) (leaf 9298154428528259072156))) (.fork (.fork (leaf 9298167940976408625308) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))))) (.fork (.fork (.fork (.fork (leaf 53332690001951) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 123710025195735)))) (.fork (.fork (.fork (leaf 140202833862875) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 122610245099679)) (.fork (leaf 140202699612319) (leaf 140202699579551))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9371954918371161194702) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690018385) (leaf 70925010329689)))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123710025212121) (leaf 9445746397716005126304)) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))))) (.fork (.fork (.fork (leaf 1859683) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 8634112179769926238370)))) (.fork (.fork (.fork (leaf 1876069) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132901)) (.fork (leaf 128108474179749) (leaf 9003074085041039229124))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 9003074083391570215076) (leaf 1892455))) (.fork (.fork (leaf 65428391780423) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 127008828350631)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (leaf 62129453998121))) (.fork (.fork (leaf 136904835916005) (leaf 136905372803303)) (.fork (leaf 136905372803301) (leaf 136904835899593)))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 8855486620552901755048)) (.fork (leaf 59930564976683) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 131407411962059) (leaf 131407411765419))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 62129722712165))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 110016824868412175078228012)) (.fork (leaf 139104396091627) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590573)))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 8855504637150434525356))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 62129856929839) (leaf 69826572574823))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485231) (leaf 140203773452463))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102)) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (leaf 62129856716849))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507057856721)) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315699)))) (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 68727329415221))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))) (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629)))) (.fork (.fork (.fork (leaf 139104664576229) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243))))) (.fork (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751)))) (.fork (.fork (.fork (leaf 2039929) (leaf 136905641238745)) (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888))) (.fork (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696235) (leaf 69827243696219)) (.fork (leaf 69827243696187) (leaf 67627683504187)))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 9372081034554964132026) (leaf 2072701))))) (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841345)) (.fork (leaf 70927023743073) (leaf 70927023743041))) (.fork (.fork (leaf 70927023611969) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))))) (.fork (.fork (.fork (.fork (leaf 70926084087873) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3293443)) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3211535)) (.fork (leaf 3244303) (leaf 3293455))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3326231))) (.fork (.fork (leaf 3391773) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007)))) (.fork (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3359011))) (.fork (.fork (leaf 3309861) (leaf 3211559)) (.fork (leaf 3227943) (leaf 3309863))))) (.fork (.fork (.fork (leaf 3326247) (.fork (leaf 3424553) (leaf 3522857))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3522863)) (.fork (leaf 3375413) (leaf 3391797))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3359035) (leaf 3391803))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3440961) (leaf 3473729))) (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3227973))))) (.fork (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743))) (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3178833)) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3539291))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3375461) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3539301)) (.fork (leaf 3457387) (leaf 3178861))))) (.fork (.fork (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391))) (.fork (.fork (leaf 3375473) (leaf 3408241)) (.fork (leaf 3441009) (leaf 3457393)))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3449251) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3473791) (leaf 3506559))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138695))))) (.fork (.fork (.fork (.fork (leaf 1105931) (leaf 1138823)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 1105999) (leaf 1695879))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 1138767) (leaf 1695883)))) (.fork (.fork (.fork (leaf 14228217940) (leaf 15033524320)) (.fork (leaf 15301959780) (leaf 16107266160))) (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 86871082516496))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 13892714512) (leaf 123154966773776)) (.fork (leaf 131951059927056) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))))) (.fork (.fork (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 138548666662936) (leaf 139648178307096))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366)))) (.fork (.fork (.fork (leaf 10603847710) (leaf 116558836432926)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 94569274638376))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856)))) (.fork (.fork (.fork (leaf 131952670539816) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 95669054717996))) (.fork (.fork (leaf 98967589650476) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))))) (.fork (.fork (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123157382692916) (.fork (leaf 125356405981236) (leaf 131953475846196))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 14228774996)))) (.fork (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 15] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 24, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),(m.upC 19 0 [17, 27, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 30] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 30] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 19] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 30 (by decide)),⟨(m.upC 30 0 [31, 28, 22] (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [38, 44] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 0 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 48 (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 6 1 (by decide))⟩,⟨(m.bitC 6 2 (by decide)),(m.bitC 6 4 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 4 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 19 5 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 0 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 19 0 22 0 (by decide)),⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,81367350284302,151736094461967,151742536912912,327691245096977,362875617185810,327692318838803,362876690927636,362878838411285,433247582588950,433251877556247,332092513292314,393665164447771,464034445496348,94567933251613,367281180872734,393669459939359,499222576205856,376077810765857,499223113076770,23356280867,27651248164,19596021797,23354118182,27649085479,55572729897,57720213546,62015180843,57720410156,62015377453,62015639598,62013018159,178140481753137,230917039886386,195734815412275,178140479787060,230921334984757,195732665831478,512426380529719,512428528144440,512430675628089,512426378563642,398961164933269543421546556,55572860989,58794086462,55033827391,58794152000,63089512513,63086891074,34536232497912903700548,178141555494981,204530908565574,178141553659975,169343313154120,239718501879881,204529832726602,459650894303307,521227842523212,486039173369933,21745864783,25503961169,29798928467,21206896725,56109797463,59867893849,64162861147,55570829405,32174977212080062009438,208931102888031,477245766996064,490440443531361,543217001664610,477245765029987,472846644777060,208932176760933,208931637792870,490441517404263,486042933760104,490440980271209,552014705430634,490440978436203,34536448719079703908460,261713567125613,512434434576494,525629111111791,512434432610416,525628574109809,508035312357490,543222907768947,525628572143732,543220758188149,239722258862198,244120305373303,525630184984696,525629647851641,525629646016634,31947657339,33021399164,31410196605,31409672318,31408623743,33021464704,31947067521,31946543234,31945494659,33020809348,33020285061,33019236486,26576785543,22281818248,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66310475919,66309427344,67384742033,67383169170,60941766803,60940718228,56645750933,302267762492004626020765846,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,556419732115613,547622564827294,547622564303007,547622563254432,556418657849505,556418656276642,538822176313507,538822175264932,538817880297637,279307900653734,279307900129447,560817778692264,547623101763753,547623101239466,547623100190891,560817241297068,560817240772781,560817239724206,543220758712495,543216463745200,279309511921841,274910926442674,279308974526643,279308974002356,279308972953781,270508584964278,270504289996983,560818852565176,556420268658873,556420268134586,560818315169979,560818314645692,379611858025047785011482814,33946116849130403926209,35421892403824187412676,218841106616742743149580487,309522645737434884140306632,295005647204103767823323339,311907879299243541086212306,23909610725211147210963,2416152789,4026765527,6174249176,10469216473,36780085467,38390698205,40538181855,44833149153,3490025699,4026896613,11543089383,37853958377,38390829291,41612054765,45907022063,129756600832240,129756063437041,129756062912754,402469848453363,398071264547060,398071264022773,402469311058166,402469310533879,391704363136410020340699384,33650536567599693697273,394124871286943072905269498,33945864629959086248187,191337842970876,200133935993085,186939257491710,200133397025023,472847183614208,481643276636417,468448598135042,481643813507331,472846644646148,235322603573509,222127925072134,508035851194631,516831944216840,503637265715465,2525699946428766109927489310987,110874169612,86178107661,379619974628471217820340495,257527913381994995692802321,276870726549865660946780435,111947714836,110337102102,111947911447,102821105944,110876397849,114094936346,4209126706414113260082641113371,29856974723800339790458176694391068,3783414369405650210799482769693,25475964284228668315065503156441376,473913975381508598435877153,494455678061052546466844963,23041778044314926414897535674814757,2060145022143449308805405741350,113021456679,116241895720,116243075373,301056917940763964056211759,3793203039553154290014651683120,2416735832577565334771339530546,36750364204313750999348,461828554846805749273661750,295010370147117758516138296,278084965896596592349352250,19797493857452180194914308276293948,33650536567599694778685,31288614639056880046399,102284235073,2436495720376259463441191375170,297423793991242605182685507,309521760167592166357209412,28042366043830084112710,229723062631056051436032327,102284431688,110337495369,478750269027835068952154442,102285480268,113022505293,27747218134252147839311,2535609513438380717716632736080,37783417958417406103890,309521760131528172886528339,2535602258997640921872994177364,308303240906006947791933783,470287788290532664729211225,20771653705709708188292620749050205,67797605706495997883648211980384342369,309522645683378482124132707,301055294375075096216506726,3119739471842978618173023195497,664302963572076130396118206641637491347818,2535609513438380735319826698604,102283776366,309522645683402684265075055,20771653687573164220604610439745905,309521760077484981921517939,309521760077451992008266100,170161387157184808187556202357419348345,111948763514,28883300220580992939598538756723067,301056475002715806500065661,20771653702081897369456455469699460,37783526058004213338502,102286004616,37192671763905632932234,111950074251,102284038540,309522645737421677652578701,301050276302176920407773584,114095002001,116242289042,2535609513438380746302056534419,1881880445346907620353327534484,309522645665377284733538709,2466266734841771506305476989337,34536232493505190302107,297430878405763610013012380,2466237713242430244858865783197,2436495720376259463441191571872,2466273982050450724810612576673,308303240906033336071000482,37634654943360616010148,2535609513438380711117683921317,309521760131528172617109927,37192671561568915329449,3763492480381408740881655828906,37192960000856571285933,37488324078818037895602,37487819638276377055668,25475914766626949163754738743677366,29856974740725743986936139547644343,29856974740725743986936144111047096,696982703330798953933988280747377105998269,30830530399284500837764638853992894,3109780340941191454815375233471,37783526084399740719552,99062550977,301058836456188620449812931,3773395991840173693417729036740,70456386216624323759461067773664432584,309521760131547963826409929,111946928586,115170382283,94768239052,37783526090996810486221,461828554846790351815905743,30992789678531565876414272769593809,30830530399284500837729454481379794,116242420179,1938453072505124126963317885601132298506709,479948568225676996370371031,70452816175774495827795735522111001050,479958604479581744309408220,70457359891139638563532955323616924127,110873776608,696982703006230821012279327862065770959333,25475914766627096899847914417197542,25475964356764217491943257934303719,30830530399284500837764636974944745,308312981777792938081489386,301058836672297609680687595,4248764971648702732978275488236,3783299521304960605267365433838,2416735828444972180940004954607,295005647204108173386584560,114097164785,31073919316944844212372974356173299,29856974740725743986936139279012341,115168154102,696981374102783355927101626065835537732087,127330048883915144840407623034953000471528341777533912342427789735041375258408988493910527]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 216128185489729414258414831864240958995932874992256807334168158265867702696734915430015107978180195296904914807354916695100767866411765562648300279009418078065904399112291522306579810419340347793603695705922117580169823462728046650605677677218031291451671691504909785373975288965373645418174547963720619340122482076107397796784440476466884297829456987229753685987398284881922150412264401950412128095921523506734631543765019395186457102940345300744954329291691995790453228740322545499886491649388474562659021464222168516328599589238121206052391962221079464132716549293851767645669619111176813007300703918093227215454038847620870934249104453786925848353605573722620671671053078817125422614126810146797382105932595610527000411302830510673118953293803971477429697507511065772900299331574519324116980016130441778375958403368805509092714558139364624186857647404869761935537382746718690210944291549639789313854902790155055526226946410746621499845252689920615807527952339273638637554151454912302403664632508280567615252392221323396377875964731029761018408096744573668916489701922826789794659065429600112438401448316626793466074665123814351825889723901692254210366589740544349655035809070488769805412566276798453742677354222170251176885599219362120625034472698324213499087487931435423170693402146252744345751258412979011710034392088505569231328970593524960865487603030642652817647463650083501796228983961238024862324604022308484044654875411886356569790590797572916043930407999246124866127314536082432494653905569077754858897144639853059183511171575834667592492521363461975767390989619901043709215223660180791863407032688687436538340449789249681902208397080542136965925400551063291170424257566360079441372958156427935372280551108438599335782820066306813067671085421788984344710435771427417407308983009821010647171096290390450857550098069687473822520693250783849141620580248453380975659568936664333959470187456383617180588177077208027220527922159703015479388399606109637260635665947491126563823079105541503095634928438140311228926249910919524412198515127559453896501982776436694745299618074970455103022301527327189286137213921168843714941884097413053824031812464053648602699104912636575602469919772566082808557148998365406570564496895065416514237917574438958775180157991138486130317487287006105904483685611442757055327196469560036496457559112902635706507492652171251447481769868809323867817957211857092217171960987189760611741810355105230680121190420883502188018794809500039740152373849193220002529863535987353190390910855149554342053390580733915799198541864412310422529773490936950786932286342825066340687223245813162572892756433111004382203753886749392809117700317988360653377466066817395298684217310491372612147339251103036663521935199133042879389677792445334080628282020994555540023109348088017930148457262896887303057752383681914119191647532034160732628680624458808015741048982148513036575882939072551653347521101827795740278314435259474420139904875755976473651822818850981546063599423365961634765703432618373232756928811608470548800306153460899195556461407918073155056779687145508763618942336286015090424406858648945226015821954818195671895859326019039359298059681049161464019944214998305408139643223227926255101953468639587341372370824722751194629859288023116074076655324226707874343592135420424499687815231507560229292281139325932986896417552605838371816445067154449572103495457681828801898724254265545539922662514272597396529377220835816930545050962616246363110109091778370907362619514142029025216468360896180044868074954573305226303675213214168986751424520439040332349357001355941592260018071795824940862357866357343512729044547856234766887741669480523026729819771447411779243959558659826773649765925857245910056941865278391516765792627710581666699051968830056564461424849474946485106791405473144212587917808314901270727900153414711404118323245291423679342437663902080417320208632483667626532539103251404899529595451644702044795553438912599224832939478584132925476643660000516106607980330469657639747150931918492563220302543459528205835837097795227605528845263248963031112686109189325721270538833444817301845250763784386897868063288626939182947377061237624280141021079909134412168728153814407327911773063143501280828946762666339299491941766853127931694417912875234055124969412747951383511042)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436488466673677722497690833443,2535602259293131190784249074247,227305210955793596409877069,116242879055,25475914766626949163759140548285008,309522350535497500080345684,28558900523671824005096054492926549,3763492480676610742045980365398,102283252311,3773352469772257303686535320152,2436495720376259463445486867033,696982703574088768684406086027454928884323,379621450313938518376616551,23041728506161468258095874416710248,2842457828299892150154004599402,85080734083956028483959120700346536556,3367345621852282965716307153517,2436488466673677724694029636206,2080014525801965732134944946546010033033842,3763492480381408725488492253811,3109780340941191465814249509492,25962752021863695313034906650448501,3763492480381300654490599133814,3763492480381300654491941311095,25962752096817538850997489246409337,111947453050,113021063803,3763492480381408776077034001020,36749337333016075899519,33650104151658132509321,305885979580639835958940298,305885979562621034839184011,114094019212,309522350517430315079471757,305894981663805400258056846,110873252495,295005647186089369313841808,109799772817,2080014525801965717620751525415156205392531,461828554846790343225610900,2416716485041508486718147039893,29856974723799011120428926998319767,1328613907380509462449221802106374469063327,2466199027616526871086307971746,2535607095586795566837647446692,85080896313544063617944993504364597926,67797605706496000835523644320311874218,309522350535497500080345771,696981373615926283982748220930853237166766,111949288111,2466271563903663596975080739504,70456386216624325530816945786311742133,99063206582,696973397761173752458366480077895551161016,30992789678531565876407676504609465,29856974723800339718409370964759227,379620269776376397172642492,37192743583977506771648,3783299521304906568672933286593,26043881735241000870702729293337288,85080896283817780883480220993607144137,5709671402691565407028321741493552573827748557,696981374102783361978372380764608531010255,116241961680,19959772940113096557003625862894291,23909826915584906826453,33649779844097590301401,35420667275173707649755,20284846164662158320711406885868254,23909718829193849737952,3451291181574673605922910800377014526118513884352083647565275157402342,33059484033738884518632,3773371812585659403318149386990,23041728536384761322409794609124082,32321614270791040504564,3783299521305050712447506158325,696981373615698460698393135481845781009143,3763492480381300700669818606328,24339961183164980600127593654915833,37191554706249824998139,102822351613,3793203037191682791817545257726,3773395996563116707419159270143,3763492480676610709047746138880,32026394321216353145602,37486702611429177889540,470287197922664710911759110,459410703171527897864082184,4129922732009881286858633024268,162181069680248259861680166990502433550,6277847115115664626074811006972389841556076773028469314321,51428246223543304788841679187218582381100570343479587086701331,51428246223549151509101961437803157329432187994207798575403796,51428246223548785910663398655284434931205170222093636366930709,51428123596967118460271527399191944069843952104665713046622998,766338759927525434496386519549708885059292732523975447,6277847115115530886941158559106609991545705814522548097816,51428123549070786087952218324909024523065172465851903989682969,6277847116212326213518541856743835503427009594825756283674,51428246223543304788841696467588324341973923943229595398869787,51428123567027525731869344255186203517275407617188293694624540,51428123564033273137328618903502307077800353173374493432648477,51428123596964925315557050028731729864136209418529293755912990,51428123608937181843778869042431535570444184494338220514775839,6277847119135150940657971576806932963453934846401286411040,6277847115115664762191082062400659606237260050499371963170,3763492480381408751883483222820,3644650234838908650420291539750,32174472685761461818151,33945143970446965805864,31583672463447323906857,29517817253581004346154,309522645737445879256585003,31436639013189729227564,442483380261475680100225837,336094070185619924984599342,355439244482743809409618735,355439244482730615270085424,423142632912737698656752433,423142632894712303955415858,423138205676134613663028019,406213243949297436000260916,379621450313938522672108341,297422908529495076428682038,297423793973223807016080184,3763492480381408787059264885561,3109856503562975099229216084794,493256788495342665231176507,493257378863210619048629052,4278468278593876283036271448893,4090272371908672979719595070271,4090301392622498481251604566849,4209143638755366494641562391363,115168219972,113023030085,116242486086,475112864947218479671546696,475123491568991181428036426,106578547531,106579530572,484794307758040261008233294,108725244751,489619974782594029768020817,109799248722,109798986579,6277847116577210952011721205235488774763197901086898688852,6277847116577210952011721205235488773582606280369487385429,6277847116577210952011721205235488771516570944114017604438,6277847116577210952011721205235497237391509156080798045015,6277847116577210952011721205235488772697162564831428907864,6277847116577210952011721205265213842963456355824250557273,6277847116577210952011721205235488761481434077219401208666,6277847116577210952011721205235488771811718849293370430299,6277847116577210952011721205235488763547577504271491306332,51428123579000512475779058899997907436042517181845696517411678,51428123579000512118880020114262798547288094602174367745872735,51428123579000512118880020113289124039233339746859986495214433,30255578934535570723682,34682797512225863111523,4863953572553266022,4863988756925354857,766338757295944934960157459659052327375169743500514156,32470161148247404024686,51428123441302576391730056367502401813986500428373876024447858,24795342688717003559799,6277847115115530886941158559106623292976348532416350950267,51428123513140132148278673805248889865343871685137345308169085,308312981777792936201655166,3763492480381300689674971222911,25962752021863400147115333083206528,302267467019820483630142338,99064255363,696973397598874853089400212283006481109893,85080896313483610685307660605618066311,51428123441302576302527075573379909247843627337780429463655309,26714110365535969743759,4090423499148424518974465577872,85080896313483610685307660605617279891,6277847115116021595892330035310985839385597299916633183125,85080896313483610685307660606423372694,411048357058066173695497112,218840368692951995351569306,257527913490109977001726876,28272909946428620036618197497792980186855195902444513173346925497581212575,84415389364680805606876328701983331233,279811905220486822755186768686405522339,3763492480676610673863373525924,28883389355890008650011861386040230,443691420259010822885675943,51428123549070786087968551878521229569311414447008628863833000,2416730997464582686614689026985,3763492480381300674281539539884,29856974723800044570495395517993901,244588337076039802588686110220977738670,680636517184281176642360187802761217315760,51428123549070786221756689516092763372279482101742073025565617,6277847099768380939868028861588356116509884885981092287415,33649960036439988278204,37783490024808610927550,3109852882245806566348700849087,3109858921414632362678089487296,309522645611320897482625987,2535609513438380746312258524101,25475914766627096899847911732515782,28272909951363526206507353828598152031043311290747305733828668145464677319,256315592694814884812985288,4129921513785785709194967847881,914746799889189085788320324952080806712266,309522645683378491520422860,3109856503562993133419739550669,193451598171349688572154830,35420775183421598569424,290167581445112009000784849,290167582453918325531743186,168822178809387606603971444087015478228,2416720116099134423836301366229,259947093583189105867264983,309518217906306064357266393,30992789678531565876414268742538202,290175255524937218701300699,29856974740725743986936139279143900,696981373615817302942164531988236096934879,270830672298319798999454689,291386101481408735602807780,34481304692310739782954165007094758,29856964820279730287453196325000168,301058541308287839143498730,28883300220580402643788181124977643,421299188653489174683751606199430148456383508783917946209039193074,34093618750726335108084,51428123441302576659338998749869879512415119700154215706825717,25385746407323602490359,51428123608940468572185940145417380011465402447587418697536506,461828407020607583086941179,4050661917871631396599383659517,85080734083981415483268999769270227967]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 33717607536872959002589875263733995986398732524445425627949095401098856679049586321441585058099253209511979958104242279926870814803790517466915300748709700712448210995981101791852239116511368940095556994333393150406313492477563417217827571419079765037780173105557177078714126205568384855240595609221367975330426623397392782179061979345820902963495039538584574514646414741187624107030909711451417443545459982121841804143629474791250812459848178734127375417422346882699990671592662756082780248567978827093091064201067740272807479440685568659650520804921788149834584130416209946090801726526221459978310605082483202576600457473550681979698462599558323419717496942911879461970038698437757799490141458823025436387181892603589704251106679316213949071527822012881074920169460941338364528273980523657308187503088442820526224380464856089746531975287856171483679857235941574104085299435943730017652668522203025460319697417910410100413198092992951493362217108253612153512630173217868581262066772810946233155615729362752199487381318808620387006078554391322806936761140364433099168367143684580140371583921168987128430863376246593087212016464521633735482803104773499778606159582435078912446316750737794000779170085378225193765494987795645949496252562306846997802841054343809090777333831151180170969111038019010523614704683975556490567628732997714161721344317024661210324328808928308052681076531214992108554935178172139763346069370626584132088965961687415018167810827471304869781517368969754009514797127087499401529055967269065507392136697051114265968321301072508163326046151964918254417074947433238399574117860371836448503392358506695288689671045299447140993355429116946374498112685454620491842191723292482194087318848506307744003220359565060530250994482373152534452656751756761526924707629199985677511734772103622529295127154617448179853619630479885802079683251833864202209638106102207068622383373636740829177032535697741770262698536896092061003989961387445452934444770747037792661848894231780763110974576460429291121804679802935101943996346284764149785984347069656192507645343893030374393766765864504376032858733453895667705866213069463489111451273176256357050681925116844516339344612826517763796284699844014620753388867016884879058455715238560470007707349734509788407476912241203686221303895767511555171304712816810766829802394230629670975868182584461158588833310159938793505980770799918999265776092079612053408036687257215342310493682433072425098737270405433348996620020949066521823729408704623988946202089436252736423086064761363372360514853427340691296390205473001883485193457149731757007901734167705489756991179218643990995078245480372557329520491965149164682636858738903837173625596518009569670313724309667675435786495082203958451459082152694996284718583200151875665177516199359287528537904710219629278715610230911806031063660237909306520544652653005123714726373495840929875009017020350633711840947125807239644166079455905697903046653446720786721037602439197447203096439231846097414499991621971147760285859743661909572687096235850520313270366643627408922749432250286489738523025969275705681701653751550323311344146484624078460711853462359272985412484182760425823243803750632690465021046842744134170625012874894639245564074711576043073881933626356866542332285426388401172857372313051442435646996676388061440422137172503867637529392922755370163033443740861807504608888442162008853625835244359977059197503533885607679381541166263923760130829056611572354102405851847688621805621607310638001311049475047867423462914787114212184258813013845132173344153604806631060307074516683163142685792768465101702451909599321823215226463170123134898110887673502878972974315140925495679245591440971558271004732768558906986151359163127515468942348502516972409713225186964441079936130172849316889186210699977254494138926174946065500662586314154518289956356062844554184)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309521760167550372834743297,3423140386208715779,6277847119135507894141935938136337454605756821029669213194,261155133526676654541411341,222466703393909317098968079,304676020545159103629890577,23204334450932379557535878146888723,493260478438632557954405398,2535609513438380730910772794391,421299188653489170297685620264086936224045301114475935659600024603,3763492480381408725489834431517,24339485792427016597706669793252383,3525804365175551058874964513826,51428123596967118460287860952804149116090194085822437920773155,290175846811662643952751654,33059303711606328693800,95841326131,631635859755516942799583184777927449515061,51428246223543304788819901115735642317020915155422105895343158,25962752060549764298615998326019128,4080405121582948001592711844921,217632328424945755207799867,3763492480381156539303864472636,2387032521352044518912463148093,3451282953449383292073452606567858267931231338768353975828136890111038,203121970107112593835693119,2476177510334501924960393040960,309521760131563356989199426,36306507388855183971396,2436557382677474330519436203077,28558890586300848794977315641627718,90473403464,275661651120449283133969481,244588336937372382973137612716209869898,37487819466748268155980,37488107906035924112463,309522350373304133230171216,218841106670827709916255313,209168962189961583211582546,4486124022847378516,170161387176995477069626962895728022616,295005647204103770776638553,270826097397764715659138141,74445774203715786664649797383481398367,36749301299813494133857,257528356446190115056555110,33797732162838648165483,272040779520321841877619821,67797524626382444011397843746247808111,231611678348552996039042589917510299748959783909953582205265162978774993507441,297422908529501671079777394,4549842084271745955562990895324377148685489267,478752777568851908727477368,281709381649664939238495354,149555675508627120747522684244203803773,2535602259293131190783443768447,33060384707474399073409,231611678348552993829502779061398670840642305341860821363092327585328019707013,13630789516704225927292148277974151,3644650234838800546445638767753,3763492480380742148762907874442,4090301392622498481252409873549,34481304688683962324103680413308046,253908023169185270478725872963636597904,24339961188000683932649102191531156,33797822254624552359067,276871759909884328860095644,227305210955813386277000349,5709682301696517132684382637595283649372755107,35422018535405181605029,6277847118770399952190803893407603910750324005613222139047,33945143977044304172200,304682366134969280585012394,304682366351142062699189420,766338757295944938283227449106823388922919058899113134,6277847099768380934416199993487628971713808589570213582002,3927605124642084019,6277847116212370831342492530195164823614293242298141414581,51428123441302576703940489146931195140683299173385023337174200,37783417916627104863417,37783417958408547636410,51428123441302576124088442889415180768997879452833580072211643,459410703171512495842432188,459410555597559907776631997,459410703171527889005483200,513811036672437910421017793,6277847119134615722773871618108705393365206580833293341894,411053227052551430178739401,2436495720228649453464509322442,3525804362961725590651708675275,4209143639198070324804252406988,3525793483957514632296224036045,2971186667866548685143282324686,4090276000014495575089557378255,10304553583165017636569135665091793,8600633083084024112648552952435922,10304612958345950833597208045688019,29856964834787577992600490628912340,23041778062452503310179474363815125,20608176124192823071773857920718038,9087618921352024811390322480583895,85080896363065285472934564519535351000,85080734083947566003203784101304636633,85080734083962073113039159651401110746,70456386216586847059251190246918001883,83085512351595613066579389929799947484,124232813523199499542396869181042300533244967458013,60664682252001687756168255950697324383790985523155014730847463,37045548195469024040169,29856974723800044516414816594990318,2436534410725430145565474985199,2535602256193645803446979040496,2535607095586705494857716995313,26566410085638273340661,37488323869906533651705,37488324114002409985276,2080014525801965732132583763304575209903357,461847149182795861154796799,696982703574088819461061451322748981089536,193451598099274489729488129,35420847467519326852355,37191878787283049944325,307092543171918399801234694,51428221703620860755341320962032850318267892168167987688150279,309521759915322405422929160,430393531643407235837728010,34536502762275232355595,379621450422038109479048462,421299188408259948187195008999428687440564616260342901868109665552,6277862087835544904631217865098581799100082076588310435096,28272909951363526231036267063767865490466520877644450912543271547587958043,2535607095586795531661597349148,3783299521305050719057461843231,37783489987422799664418,2535609513438380704520614155555,23041778062448813961316353404704036,3763492480381246611295070229797,3763488851832612105955277444390,26566410217580742481192,276871169560024181851690281,309522645737445878182712619,305885979580635433348994348,421299188408250972740710765495852232397662901714238128474744067373,270826097595949486737200431,2386996251363792715008245798192,309522645737434879845340465,163513705120849009428325977458597369138,25680894486230087537975,3179184777706134175465432159544,307100808070002313457341754,270825949751560991858005310,23319422911065019684160,35420883496316345816386,26566049797667009369411,766338757295944938283227449106823388922919055946323268,20203696714369596246749858442810695,308312981777786339131888968,308310915688318925056415050,309522645665377289028506961,2535609513290770771524779251026,2971186667866800910915966473557,25962752021863695313034906113185110,84416120086088964778120943507185505624,85080896432393562271902303833058973019,461842574390338157274928476,3496097430124663032834954892650,10385851605610567035968202602878316,3793203037191682791815397774701,20528056748832210384516832245716338,2436547711122496689609221281139,421299992196014200822059429921363722310650065021025656034726679931,276871759909884336914470268,301050276284162521898816893,421300393955117050413295796866890187324064470057101336755210982788,231612340970130409393444430903913501880853830205986477599133396690626457539979,83086161844296297776240185505529599372,1393966071762472687780312526587237726492045,3451282942199443719571195992252472658073184616920134420640504799466897,380830377106427428381627794,30830500685095895032000235791357331,3763492480380958365525756188052,6277847119133500658289360674219452066923169070513199682966,421299188604392439751001731746398968771186872777318622228286182807,2535602259293131190792571590040,11419337351559772058896705736521027118724126120,3451282953449113527946314894950140523266633204999784313218017920980393,51428123576006990765796133318052168693663237622701469507425708,304675872088281061843178925,28272909954656142725129536354943984770147721434818747953064086885515564464,421299188653489170299335897187515516337895153508159480687265486259,17039707665120274088873382851348301961787217334,309521759915375181712627128,1792746345847420716211414242745,96247576853133632406621654025413466629212715480540108083992331127645070781831368963908902374068065726,2466271563903627561574280107456,307093872184388361979368898,217627899927345770741667267,203120790091970217423967684,301050571432061099081242053,2337461726749400340256096916935,24795018356958080570825,301049538324314381729174986,20203092527087496386024332124427723,29856974723800339592247008747099597,29856974723799454220641849069540815,3644650234838854613822638233041,28272909859205829131951341198261893088848094096644769884794349309831288274,28272909951364731802368383075805780750908999563834455371065717160676333013,3644777174263631538324915099094,3109815400085126236027799639512,10972968550603923992478006673278454491239421408,127329866306598994606078153086268793977266710027882970242321294918002478903454563364771314,3050387024349236269293706843636,92968636646836758175217791222828031560537320113748818170418518428204956499654898064835141446431610358,421300394028676836374858462068090844627279310870800814620023887351,141255342381473006358953276878334010918745854833905262802078993058741273585697774038324735]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9751350074884943130271725211702587976350637157490473047020148851829591688320990784114423442526607849270194932065164925320513444480775876629308462830534369695442162422659909903825618660048415510873041139977003106681901401440906224009896412270559781838612101212890109780004901595508624789939573361273385246263972182276964668150425017611050632367464383825391370127532258115807695891168269680646189326212650637700934357073384255457903943722876706067611253772315916338259129964416830241795592772154777029084073428556108161503792831445244113086597952741920372672499406836912223863196722308524730277227278721431711245968524600615227110378679324506272572056352147805074343684323812526809771162705119646392057188601218676635782960875477978754910256083818946602827915288051942703731197663376370306840152228033459545296300527057306698192302021863202447886692994907970553407133455917118586143674558389500492008759174027595889287877266134858464836886520469563138903081352292633118712720008938738354318302577237844701915578715647767113388756698333858972479352686682277184938136792782369027755770566294967364384611891292621429820705064524269012033192607669130592379108125752147023860026321240569575750132297655378870305027695088851964099811771207286810241199523543413972705260894140555183385861737449217694133225872769846525352641390173456765365771556499097433099208411461300766174305925006377852639117078103934137620636257389353909318987801269558639345416045344911761081992607352556442853937555126770274704846565795712534705952151933491289241368295244374182064903938830971499032689186394403128279072149913861229861942183293828873398155416134955330688576035482373569308004757088594102638774279723719031445869697218547712127528532308572290027071716047871163674463694943524898919088799580431635317663328494221555759919979429580613247556094870232011469339444535082253405380647221641566057003491400626419674459744824620423091476740074460274830514149123730858140336975643650471951570906054420992750136199826241462379316042916706703520579355569816919897127183838592269708314638116705864370942264914539981263083933828124001219005437557439606196037487237721375397618544948902483039156378501810543922690950194480460192776639906514193555809611590395574067039811552238574314594273702830644330511082634559422290711875770822519277354173676172851524834393765917321287815913312756458193506961962302473969919973520511894363853308153029527357459920125213539228272769760081885770920119109176606595668953542994955848552914208080914605141571250266907596533756030961138628134211482212601951789441244690379282165248688029063094106234373185836620654272706251485221415560315703618611499736477130286683350980920748706782643027840902581775866507077555832037926534613367464122954274559696371502922541677942334737526233128580021303005924824508202721278526529040950395026440875809573975743104821987816326761992629194842420287120790788065961352933925752490899323029231604011265772135549784355519218573332772966985371924198854674155003278990084610579157815040063851434784000507595264298303001887056534152293139055822267254938297512844605599718813062033922545869433028089046602042713097097694588599966783094540602838006470665661979826577046914896846898547799719618962787941446768467553948665187956272459640999895033591797687756800783797478334507912758552103328428844449982214207332078116415338008763403816769761987202283998660276329852880554853499014335578169680008226399453618216888679423824157835020581451088646325577311983601512717012526597063243632512768038647394202476207167043414511582376426398735155964333878606753358201561514305391935185223412940428536034343664619031592332749640974422376538198967424743129641429840018761098443241506786247638)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51428270755453714708757091291892750315029545362921885476492912,493255903213783105795987057,421300393955117050413206572107358750859836305662811147518067250802,29856974723799454220597860818654837,28272909859205829131951341199377071920198592417009684235553032802039699064,1812555803146926324958976579198,3783299521305122741461758973568,3451292827882920631622643344035317342570884712118733435177842846373516,51428221703615015863851036014205194031932182176073715479910184,10304583293725074879822016734467881,295010370147117773816502059,4209143639198070324807473796908,6277859094680280853922835262936836123226005259145828013869,191031531319292801675958062,270822702007711306288633647,28272909938199087400347603356354298476732706663898138369236665192818841400,3109849250008075445639591139130,2080014525801965701904715870424972638721855,6277859094680057846470850930429459723800192018795612510019,3525783811222792113366019249988,421299188359202131947367043396903020161562734776650446131677796166,51428172663760631337099083635460457530381736308361246538635082,2436495720228649482054496196427,284124281611710407660214093,28272909859205829131951339737696990512093757610283806451294230834227320654,78947109271322665666873406306193116004653240162152799543629647,81357516337711151080186349444704859908436544652826988796581712,81960118104308272433514585232659418093904628465855559367563089,79549711037919787020201642094147674190121323975181370114611026,78143640249193170529102425263349156912914396355621426383722323,78947109271322665666873406309519738214175497852512822801373012,79750578293452160804644387352363697305914341659044195961280341,28272909859205829131951341199377033807243376790670756659566051502768396119,673062792067814573817506451405178205111636940075386120668631471960,3451282941797586563958904222725375191127735986707510918857390382028633,28272909859205829131951341199912317032869755398854551922854304464112916314,9710658085683567751489458263614106347473924695642682070875,28272909859205829131951339737652416248274301993325005081829308554417411932,20642754342760997081654506120856302159115984223245080851838888078394879133141264701277,295009779797226828402890591,19797493857452180357076884233918309,165508845783010271029999256279255357287,11107110622448441762810362592906628391737497448,231611677566614152248945449969232498144736273897452065687534208366174210824042,56377825827973983311737,8544979007736087521064953329324810595787839721701044896035787218689284632422308301936674831210394,231612120100745936756259330567922414421354917447664273736635385284989593491455]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 965446929193180488131664393065251688570642039998134290821044083214856265025659746449554184870692062667360026348219500377281761481248909706337310990535459101946967813379750014229739314623445105656015865345150772219729143752734177023754699111148329999660810882027213537041026318693273941700409910639633921027683666376259415305595455803442106385725329616622923823842379903590708193467747609266583158586270222238034040536062179947561051755973583872611381260374558042338028488377855484341292234229305525054101087029635812613880126238659944330031175038054481861417254549967179070578208353965875901346954910683958429331940193114543993481899951066103487201262713280282323380938167680423723788545026612096239999244136842033692014337399355046682477719093577983439170131568668729971278645647165923454054999640160525842939536912132493471082456630986026301993727892680047959960330204491795948493975396292056246124338724419931803593457742543249546996222490428793951456234110235519434407227329207813128213741389533383806464344912987204507711169247222404928523224891840613951274278659942937328038759559182624823542618149988220592425742696440032085410119093194648566865376693149993831268802109543131921415457110401048087747053585341823080053350837509257044588978761270497187778671393914861009579916944954566192078411254850314531419958027716980585469728515565334871814101522123371439953035965242418350950908227502173470618485216001917656407058324269846617397284118696482104274895717911043560119702975519714188859380967814799368766685757345456843573178089984933273791575160067488348960017058272885786521977443868779985400043906373999668663135237001274958859496296683066398819732581601122936121923576850528957989005895980644404927174746258008875031046421559132002933539013844803081870557510203042763436665336629221523405200950280495174549088610165282648985503451261339634212066959118700066910715077904530699761522137203399163840912272650592606721064909623364936400085886156905783864455122585832886076447372048155096478825946954671594740251818422858511346721925483111402024885966741497004462528822013869677695987787253494485021283138569310315444504905805147023222657890863376441021509243037342181445915058240675331651130136685903817006633199803660609609233471578148831867004678839082105709529573616867057516748518670089241619292950966412768503382315709213533348833691300442471565307087852142453969871754028366158190621804395895422996042448593482404734522131712176850654409296361644918967707770665465416260650410504582130716614277173992679088740921208394216252420656105063130959759936006809401251724119425501574980238232074858188431810038911690199343588890180948801239533420662712456171270365574736287415141533622011850120842351948825387309144526002050348383916826426657722697866225418351511047769251134719446067096409851181943946296766465852141759176770954768404814151452127777459337743527063488284452366146063999720601984438331716363924959454355986254406185044831921805219071293)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [290168910709783553533024270,3367337155829698736953710188562,51428221703619034056722398988172127537749785284497165266098209,25475320552990240397851951922583586,28558900526089675608296524681812006,33059159596418252838952,231611677566614152248945449969964185616483452199947953303044103840164030388266,696973396706349789276969820066295390443565,85080896283817785163665322033730820142,2466273990020326920764349257775,231611677566614152248945449973617538296397135944240617741905903718796754098224,1822468994720084232015351912499,79750578293452160804644387352363697305917145654239585642944565,2535609513881012426525422098486,3451282941797586563958904891758614199314560302186342988273162942060607,162184315222353895374032518914072778816,92968636646836758175217791222828031517750385022942701241132325812129135181248198528796839545994942542,51428270755453712880074206940898742361626711338851093923666000,134469257745065513670484296838644696275390972827734,370025925398391831385310205471366113602333852609356285388894920030785787598936,31879288760580645820506,20642754342760997081654506120856290186129195788264619046172176572662187738590643165277,59262118229150034791484370675013874123756253488313587311188062,296219591114641966700992608,3763492480381300654490329716839,31436566948994058131562,290176585582277488735950972,29856974723800044570495393638946944,9024387426292149115675112204876121785485342576423749032066,309521760167576760308504709,696981374102595161235836397127579852609672,2003702218634042034229058901832335900317840,37635645818847963879571,256317068218148217649928343,7789277281442849524710684846332064,3763492480381408787072150280353,9735178014337421973223191815474084143788678029322733361315,270825949157147413696125094,6277865080990273737455501076350699963746147513780795250860,304675872881044339707123886,26566338219360332322993,304674101705382887438457011,1742405240112920153143686911639165210728629,1604554069186609381551642024239,985572726456086715787134918044562719807792,1713512138261102245106633447731,3451292827079230918150948620295256626801347807447042446074612431100269,3773344007291898349834795391343,231611678348528302823982615783482352917739131313301489738896903136730814519666,85080734143402544896157597950016788883,3525793483219698919139366246805,36749301304219057396118,209168962190062738281339287,3451282953047452612584662198544039790935148204417218177428505817422275,307091953344616543834380741,275659882034579010687375815,28558900523671824005078462306884059,1372184007727142952826290447714084516927966,6277847099768425557689321079077855190591739521688159558116,28272909944782712665771369099997538977675318802198017313194233355937159656,301050276284162521898293737,85080896432389933723555995882995456498,231611678348552990614989160425430898560099631335872601521148650284985535601141,6277862087833091795430808779156178083397599942101842565631]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3384068082613238558071997819006704915567473493968566434882564380104583925342021903258836285247461766786669246892415125961145542944306501347453460006691884652167245757055159233776050201991299824995430809136629377114408336530620167237910992516862105868773556372474220560394698561806224229841633531925669466244870609860477833215272952315728142948551174453778687731943037435730583180361683295638148029769378408802314546949074205210339297573622125565479493985569080246946930656036343750699705473413134926481324189854042075513242746872460381341733195569380044746808571817501238533634041587254908051071945963249541954723733819301761788867645723084431975384697114556975237208711802269977369678124802879344374886289770441675994337267349257140782285167272291556638254007940787588533072998102109343640549705940101561183519651862504529765127629123651268472103661806506484426670166504496836551794138111572829071972644181293555312411026245996180797143130141505788322317593544078636998811887238172657732476892083377245840356880713475422588648198651243303879896115061564648314800901258647924134738132424334087099513769964354257476634142318075919221132800552865173952517439284634532966849699814156965219503336032555125108720105818537249737840037272974143437355355292272026954803070725500911877447617593890880128278723141485910898655574318142040834455837812737146208452331044213230519623260808673151242106762438112526111196593106608007351173981812794373618560488386599476378558345997294818335076971548298771890296820127552445384864957125909503150209856003190310093203225869437597757191487946799869604054216742523078524874361513925751760570612016532495066326288697061192263988133252210155809311047200353949027899018744921291085133836523661153822016581010493115952231152755991737868948332203251964376108215452579107017878624142353403720571078275282636626045078101790504889429467764702696020395882922617678979644354639785141879884381943838507100836891058929804667069889760712987351573575593821324303461098036552252276861565292854277585523016062276927849466628080072356240910755572403285090266812076277618875054713236371875667891480417337477127808706127410748279387548556159820822459675736928588139707257247194300695127275897337851099962804602906536213430249890024525105835323122510656588526614790894224211365836586408171671757430069721480931658221482641786792202597735673762630115097721327313702360193044860640431434333334298638029173561748116947207465055117731636789254546353729855752262319018036209002937300089322429539360638943853193227509494134130601506335769015974576269053728107177959590460245615778829363256830731081370082562455806949353604060399834210857357087128511656266702301628964730899795974385803042754838575278936718148315576597870565856246240013659374014424221542525611267289361624244537103201802136548993929537178221832146485292855728065677073245417693975247827076700448249466118216662099843846895186013670662066746752911900637343320096117472158040924282921407965356527903334036741346400632973737692301305126349077529993757085114565679563508375345888128014782426052606508884688968)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [297422908529473087269968386,231612230569148806606879321465386141395354594966287192585001642309283199490638,165503733981900770394581780045793892959,31436548934595548846728,290166991149301652443011723,165508358400997336107648821660728728207,85080734143368687593267697174912047829,85080734083956028483959120701151845080,30992789678531565876379096182627033,51428123441302576659338998749869938950471854435926518075923163,745385576194847825272360970181831409308952672137321185,6228816243121226863909629223116287410403103902066188360442,421299188628960260716269994677433211276195296696512790037745539858,252571494337902819915676777259990653744,760353544321477104084523869471385659248504112051395385,37486918606071883733819,93547211899763013496165698263611120823386418092863,4107749086650342222,760353544321477104085010885012965621932558674493741903,6277847099768380934416199750098710111003867572614439279443,51428123584977322351110012208967449645445481323621734593502093,421299188604281679482346234397941817716028718385240708795094440859,37191878787283049946012,4107678717906164638,210377887775312065143249824,309521760167611957566512033,6277847119135150940658636353192862525045892022621923351460,22068222378502171834438304261217189,6277847120960377710398836420704836668257956488248424307623,3783299521305122723869572930477,297423793973223808626891694,217627899350856430330878895,28272977359459926679177087842704248454195464266554122784068594602097941435,1897367392491142760810343514834836885217959425019517038375527343467229722241309630,37783526016212301487041,93547211594870012735133595274722040493044910693314,51428123599941637437318829387736029857690162842291007147383747,4129922732009773215862082083780,51428221703607707419033084490556048980296234091094831788891077,51428221703620860933769062616819882143790680638271735181777862,51428221703616476428857069908065271089292531789212767384148935,51428221703618668681313066262442576616541606213742251282963400,309522350517430324744297417,309522645665370691153435594,305885979580635435764915147,309522645737428272843037644,1257880076069948437562737531853,2812717047605735539791866272718,10385831759876785952599403114961871,10304702158946406058651975116921808,20203696703488673520364641367890897,10385831759877228674463770556144594,85080896432375420562882314982115384275,257528946796050270118878164,253908023169185266345754480522927446997,421299187231150703608264757294752709877265661740371331621994798038,2519867473481567026569153579164185569889077920411236090706241500050111441437662167,16414704314583192586710905811185851363873004504,766338759660052605060787545996940057772366214223272921,6277847117308541726165281228914406176700402110644379098075,1257898212762012445133373873117,51428270755453714351945168115402780050458053000548101380807647,9168609895973645505203130618911713,3451292827079181851364742493200348404187266850602265555612703541599203,1339473700024883159549133969806997539003364,766338757295944935624771487276579792251101318080273381,23131798860925212453770066688606109883833568860919917976014801581663087025765684026342,2466237717670549623838492695528,81853548186593037870064481060550849173017295068137,51428123608940470222462863573997493861317796131132446362999789,54441304096373063964858484397990386316189644506965208805284846,421299188604440332062415778398187469741652556203733567733203114993,104451703049725297642228760056080936773939326066622760150584844310713208636557117489103249098607369211,421299188432764911063569311216343415094551588665438948009662389245,37192960029470453767167]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 3509640600668418400970469095496776314748492252377281394809867322874697150945960801189939287618514260404880258664773846336919294716212727937957493110623801109772965644010731938489068925869155555352340241769949310287796431518933658173485502586135141386943803180021872757876347226905246649120336740663801065127795640455834364232964289691628747649207598346744331325664510050430778995859244538776788983394735676756005829677063635870434614662614319796632342949384522051870855363286070777605567978211803150623990058365934241133354706648080172473611214976097376821775322389346430657587280336349547367912387810369041974588499675793636458212360621711724714809286432723569331765496381626665239608883325774394480932741485213358796698580949592424460785208371188960433785515348615864255455149363949666965682951458802955569990396670952745475332633849329579102540867912189928779523554037380437816106382235972633031839082544265707431438324346796200089291789727800190110021851662715988639703397835178703918500192815110853561675175298464156283116822201957613505875510029074375226531415962072536690578612512449160197865751792903182123917461871397754310211802134727460405049557558309255531141317617090117231732211116978297734532821738262112643575466083638022067521291311688822731242345655131651482100348791380018261013465376076586590128895062028262031363992574775089162932951947390902981810215527308104194028544681921401220758093582007243266325751166019251726959515268800222698901645730836606085666138835950691200294858737524126526354032098223011455469903149052897168882473247884532207567510874344774671655012443139721611060116103831420026407752703517282234525571484839097457345260363572189029585811332283929481147761940778259136038224928857229597098089064950200228970961914604698040755737249219214539929589494158747351908225048064901927915961711326320779059556857629373980768929507009018495252515425349391770180496342333766702670652290028514216253192495036381405193309584397773400569120863605899523238309300553119072673565926206296880456686740939332709767085910420696629309119267696685021596146194465877306410417441853564004288698298219981307163383155508624584927561842892789262887146604239704188715618517760589576910453062666155206678921262464021611077251079041729218330815986490523124610794987914938317263509641508268317586481920538111373431102746506949387018545943423895142883354523799179353591611083664394069723153241095449225283885673073584324097780306451426322129292114556755218757008927687744522829203861406188622287989718588509192797785147033697215471291998658350830847622075930175764338273415008416018538578100017314340877808731086337168400454241331414403449961434821794036728744714120408525372549450046282192433816460504187324915949400604093894500284428745586382862097084116183675061097556426635107800069994218404680778991031264816075513105336407242344937372129786063288436196767676355601809283422793738775613415805883091466779147633877139579320514551875000201971150457592269455257427204289317681213552083055879361123197531992269912708154460010328047562056450682473768458338053432776613780516936020973482223501553178893376711160175523590912986842429)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [307093723817714255209831432,5149866562522605894808111790424899906361980267050694430933164512975946,297428074212398826846362748,3525783811222792113367361428673,309522645611318701143825652,28272909954655138315271147763802425294489276035436347179726426028733537530,270824178756111697895529724,270825949931773150164196609,309522645665335493895429379,766340952269119074107205248722626993112680394644168119,51428123453277025217091036546598384450527375775348307792928224,231611677566614152248945408063231210824206612006046743473218511421922823314913,2314039737265937912907656543810108509167074,309522350427358332196888036,3109852884902137712962876284389,3451282941797586563958902126172179028367633470071017863038805244780006,9024387426292149115675112204876121785485072290073067560424,421299791328659894321751430790182157078729651860971621849882336745,307091951777225333433179626,696982702600533162113296851814684260572652,421299992195993250196311326105929408151573000832406147661030137328,421299992195996241889939907782981765471684801584577411159264501247]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 661502822764448407148560305380816886675786639513364090466781649300093616192388899148174123923651170879503460018565348018534304248324680543653826121447138232035682361490933883249649299124561715720925781830682122072119105585907263611370155479276294497934983173091240528178754305561104886962293151953602629630616688045702594084645248300089951755042294443186899815550415553082138614316761332919380912638079905103451128591093749627030509187017132017984209755944247782218833909411920833852623579886699422206924329242783161694083970248346285193917440733186904292970074345750656532194395815584385243090330802987861294816365125108811668981057717756042984859071498466826358950881849521822553066167173315216337617881659929866694541883128083554977264452194908965666275256681339557628332302212527351015978141719149413211491200566218994008279236363048518218353455857940560915588995604580551042880304907544539362026954297617607814930970739480559021146423585297739539103094281085125450672473992952001663752722581899497000162587673947177298674898772419832970181184964477479028896396612028234420054330202729547151680653195823845790578533951032495731915539272045945565436118787658689522329309801367463381745582483395202283366272590469286567071658666244161640971711475275069929321118028793934827192105346633928718743299337317500842468950462186413275919075527101794241016435013725292646338835388671495618826239301224366163913899719869838952059755619565501778056054186537599471883580631404491086620468796426144485358203128580804273557966269264715495126099408768606570492934502192267022427594722178373652406940477524768393117417967206780785262062246326353654166763055269138843653544255681381780008418177818746193824254221723469960321761723261031973299320023355535900970385095467684882440592458639369907894275522217502774722935683200022025637374337254158033269499393365169013448764210616536798647261869921989803341595980874424999555847550762878978538898435129240887743317345092725635974145228720711815324503377721536751493116838294800858098075853267959733280907362023647000177355930302509836038261521484950147593524223760408809737726686610160256153950618417762402561456642733129051884694395816107742757492380491985753494558161760322423046549648415104613387595672854245889672548461179790445234405694384145103962462909455444671992468087832772770022795820129533318084380079792365490277945906369282745397062310298637911782912588434876827621625252807805239572516054945519208764311514711111450084531904656966767522628389424479583252131486798059484976156567075378560398644568748607898737676242953404362229437893088591393097585950291440834310595094107230430958201124154265201213702066638026135403332013453343595990500907532563322805783743360578139237512216014492062748688292090207234871314631066287032376811747323764646666885463391097028946770525958761320065610615696881087974653469155003770)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3451282953449113563874775020859605198575082990837303519138567777328644,3451289536068939175489829876045914254905494623341261407782258053389837,36749859820935689575972,6277847101230105617320683172192185601869936673596451495617,51428123614922396424058249218205175881625542530584178261401282,210377886208041803706736324,207960034568812545357258439,51428123599942368366548903603766873131829951179390444968517323,276871759909884330202275533,51428246223549151509118294991415362375678429975364523449556687,24339961226686310358480019850043097,210377887775312067291455195,1663987281216199845492444405489,18580479937245705474918382355390195,70455412472758985807693058785398693644,309521760131525973862293262,290167877674017455007473425,151546921076557315087465407751392010002,301049538378357577257623315,3451291182177495899226263074982156073986724270650120746040292136623909,275659881097753320232754986,36159672096968040816518,2525695110135119783458046680974,24340010752750362510993420037791631,301050276302181319259103122,421299188408244985333878030119322081372569712251907541008034734032,165507384894864844945265952432606912467,33507798559815739810630911367389140,290166991869980949062918102,1257898212318335824243342090199,6277847101230105617320682766454858214655729440691195912156,2080014525801965721247528984259043729514461,17039478995369703277633757246130580112525828062,1499385808448488358488182104822388595327890938658409240903277020489123167602716408118904037346,28272909859205829131951335352835255702519986776034666376605974181223538659,290168763045642401331584996,29856974723800339592255804840255461,1043086264783658963812992230082713960359905477865560141386557008446716361842307748527897518068,307093724520277996103049206,63887991839138344212463062454206854688866369537441779215938255176531000911259435593452757064757616664159694561279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1337880266674720808988985545135478636488797371326129985217607944884247971404771086523420079501496529071444615045588153832190903555882068422404279343662771149094373057664100565025003683459839292081729182669813857862793353493805325045807705379024460900099395103229965147694793397791321301793718722534524756647774875179036806274066375697914790300060290818941437213067499168115941950513495204170753172760586254101965256080838936692942232405348443714386995301761570147095593572301416464712188932681237960948742664418755281456446939486163695713620962376798160527079582961289364499724835934963191957395143279789125243665835161641944809785470446531804005744714827630231029074687396569863306846348310904927702193432582128463101135179343163321558734452122056834339930689656879247425841457989973427475335851602954976836275484585023278800786244985017180914821141769175700570721283485701086673670221253147031650271252867771433295595045459615403283441722792704514995810026666353635184438139720083878559685345778185345510222672950567861245046981886447081800833281181706860310830325743967855077173720375180802607825665590461231461426189761963235464218957799967930256196264316174812066629840711397179547878402940426738074447054698972781094125299588148394973825041792815965195958023169664201012189285389766443771372297574976726206451043458870148474025183844384434223322742668271426269842160938401439304003685549946572385707518279862965447649578416866812461917224292306788592589292039892865882934835286079620420280280399675866118902634819734559999970366649360883869580732497545801875848092945983847026189992756364140432291310287154076271253995791543570457075285245303558323427376877686629940158922033018788446722627632145091885251881406043733397001561724933356917838953579015865053802039669509436327791837897668218171871248663320804556820219696877683854840449826458057326686709824362507878457058166386879318195693032712650833913799279570375320657919397043199790627825634036198517098013739806695838034349448066129437907995304717897181767507468129540268246288400118844655444784621569313153350603346369333557998719051232154756787798001137143250274250584135827415118299363931621483422517658828828174254006771772248497146599610539390648431625718709556580860858212638888744647509707132416753523552570073106537857910817392871113122881237908945431966863131242493074468332279385340415569773248420359400628738408751156564380489427217344005297427940868985272191781371226217918542855143107107957666350584633654329041462685454066910010366849098257818808015000030708997853789743713486641254941508509255480730582947878541447369723612233843698814434446367670858248374784404788950972020925506403940746559683940894826465526508634121194935141130634397425429003761061021466235212748714623877110465208115691045186753771223309887718183044068207622335742545667240381877065231140338769007468365824945634159348125916923658597108777359310751898278618901869599399921256082927635418551892087390799842352249847327143062294040561743809)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3783299521305122776650426032308,24339961177118580614634365438304454,33507798548936882687172607150039245,2080014525801965701908995551081076813111712,24795162366590891303330,51428123596949943764124768914486298467661203068164055820575207,696982702600533162112558927979952511001065,4697642929254572732696500828999154329678074357195993469653653826217918688803696433364643454086106361008169471]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 209662038138567265225747686712897730540691778857611292795518677539346253449768968639158105725183509316761042927599465505822790133662992268454050439968224329593907909987670664258284550825824909038366874230115002628849883484812252497776565554906614916799632961977844232601994682548251465062553370671577231295447196007803229164532631876146439663888517808917110275364210630895733259319922812823134354537774819034055610619632390159522290076166253922176943840077104724466383666622880213414909603306101578258328870034757347393122447890367949492239149095033592206196065980127263614602865610587689880703474672938181028801133782262397876611917249362334658968017304564804708246468399169024551389477733994241897367646859832044705780022655945713635105961762192443366091378246041502540421627272003541517446211390749732868012614711385254129660452634735981025797357383520972881949176384018200899143324860290511252474378323078497153295822515423212310620416369601725175647529207551648318694179567811737372844653158411123052433529965967752681428122289689473162268113083679057135192497634032070037402665292379148210207630297281355908354566174688116090200084005271031101263360894065299999708621178479230811208218035450597630959586267506531766562562028291045806282956945788667890163364308510832572520276964119060720152059544986021257444781113375896883614536568075073964527357325842083711744481087597409069000966152734938810564504064609152495886643622810911966334760495775479552039360176865484349861182086741689189257897162023007176878919120700285183519927263273551222526232211597521795138050638936107079623591605880522304327344557027120986494903698230227166923303145138297482028474977141651597764547176094725044386204219703482860319467873568611090333094685084657527893459488231617333181639436680857764249787766743819424496931394019242878664172103460910765362264015037734555864928399405460686478062869126032364716929798840338555444276809297009217599659080686988285363303355416026964047479277539106603222358153932617332210878714226686153826422762405025823599483232393189263834907299221863014034096620906528438659835438557278865306615795610406653956425260612641885991163731790317202899113781877900348543322625935357115118740038321306671591318887586009382163105373195592568586400033496327013131065685024064500442668771001396042603410932537610565958999451249128669704466485984183526960810183754113813730028863915836830735946873191271607169075325936433198503255704600161126920325890927552943055210014420454605928071471151315888200053571174303721369311422522879229666173356402135870958502263807161049079984466489202256599434191536849628460862996523813615694196734360562407736776677764351691175963281977427347309757130269981176146717863218367013645462436030615394387080469730611812374824139753103343633319876)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [127329866306598994606078153086268794010200920280160427100577908719959341535390104172044840,2436545286334863663238428172848,766338757474378127114341158014509058325339867494392381,25475964284228668315058909844972094,301058836564314606005330495,23041778053986332737620790573933120,23041778053987071111786897221493313,12282968542810016632735187802704984335259629260162896749762460872448133779464864665042408001708611,307093723817687866930766404,307104349844871049873990214,4090301392622498481245430325832,304682957223349409549296202,24339961226686310160317237124538955,421300193136901354885884626401414356211776059492008220650300678732,29856974723799011120373950611497550,3763492480381246631096749007439,301049243176385011509764689,696981373615817341632513648589788972851796,2822658050523853139839573467734,309522645683385077314593368,23319422840687685444186,31731822944967077962332,379619974628471217819820637,213349856354515998466567698872810676836,85080734143383199721626390246577939046,766340952269119074107205318058149525470507451567481447,308310325320554328553398889,3525789855851890149130914538091,766340952269119074107205318058149525470507451567481452,256315592190391944733565549,19797890041791246993900453969011310,3451282953449113566867199623300083412219413075948934404829483618968179,2258274672583627942038856704628,18499786108131754740537671220306554,3451282942601178239618332624162801483365848277668711265260410466378367,279289906697023172663288449,3109856503562993133414639051406,51428123593971770453077649562462660821516377069278846268646036,421300394028676834184167058234968834684490274925646375333393244835,37783417923224175551141,127329866306598994606078153086269088279280703854542815543861641677596753411080995008094935,5709682289066254707347074467598609004345860925,1355848463355920025909220346250006740280153,309522645665315703492354906,6277847101230105617320683091062543547056458357466775593820,28272950399502612558617129582614416459978707057355726565779194696295392094,379621450331966111025308514,696982703574049205384822085774369082188649,19489294688001970445796075613974139799635509934144131899384289456552538939712960930681,51428221703616476428857069908065221557170421200849768176067453,3109858921119466405711731139455,308312390509119293929661317,6277847101230105617320682766454858205801184194518018073478,3451289536068939175489829876045910930861919739942461430726238164394889,10385831774383895787981550281204668,6277847101230105617320682766425076318234977804795104175053,6277847101230105617320682766425111377083746629041170654164,26566338028043159970774,32026394321216353248215,6277847101230105617320682766425081153938256263311802999800,421299188236482749674800517333656528068675716570862127906214355965,15543196607724052288233795917712073996468075591192618454859005168637908461638757098495]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3639776498893952677072506002020634474091133090066178501730197384668629653474271109964722778299677799198978019904178546696648061375655013801823311334648229674290274768266432575441748207914911781537221195012881597366548548622457426894081375810014615071908908884685331042501876123740313949346562803053129802826219555851505516723261583535101251041125282546435027834673984562596313134537437059533025811822891473771582054724586449527869448976026907160583102708542789964456704095477874023825044223554391927037990292764975876468744847287363504641063114358169248330763767535026889576117864362905909450638928283505745248907180158348914721293223779743106219376616378739715940694973694340086113786347063624390149688707296139887078360843823243811900422755125783376736080349236181213310998029449481575321787996469218483589123908854989841123788894109371604930140699906678473412597859477719918826132677810273918413847913346506856246177409116566688406164898670078327719450254284676895136381205760184476567607609353114342228262717075753191322502613343332262972419692573147291021869101759321101349087753122439910702613903488575677650963922774546101069320659292269382125617600702427529561360602240014122930720885012651742625568222874889042601564335961554080443940045260925009841531913083755538578561352583878544016672478820628832340765842235441810592598149267913640712423001938097270421427036534925502424855080579835768226766234584122027718271718428559670495357199315825270396043765803928690804117930393441621401930103625151491785945324506852071151402337858973121040958998224593161222820145415944967066873926087119294751159523242250640988451996883701972499823502983319512426832571475422085119933049144867223307745193201427611743107677007232024362800344909695324926807703437991827555263102810759338068410250341436104641164789509532240813688324496415737314922810817004081033860157812291683035713255599854791120578742298609621542488877049136863753662102525468764890740802000904233522526346787111956822729425544859395444563718959871555190533038066144984859002069563786308667570503438289798605226394193850757271162056386926068305601824962875559508105911663944686090148088150409323343389978042717982785033226783563015629338338404723442462247181782747589413653825577498490268964872677250870570878445511277081875226677257212599257180201990721435998509164908145478866439959606093293250106593749886048965943121509475518352890907795389006478389810375106384241232552780721522819919709234192148528984530218852979183227541687308382242172728892113477677607421835988927500473814238518266187624691533174401136668389627351971137449386329950876167339918189073004175126367968052705136884853680198129440343181869065440363730091149177890138176150049263282628018874392562603135789533295190502637630801758121469020271913674699099758893004004112373276636075755992940912639040135182028615436814383440994607844734527001474183787411954679291450157031633395129790804924540641793853468322796033588572436855560325117244224106221239326330464186614602553091563666271881577422313493699694522002487453027216)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [766338757474378127114341158010868851528719522796381217,51428221703619034056722398988172078005627674696134166058017832,421299992195915426695535873532119655723312940677092566772638196778,421299188236494724123313667885043392497215539815123949545654756401,421299187329245390578409814945877418076683744710250180477392430130,275659882268902548737270835,421299187329245390578409814945877418146036192204082612342761628724,421299188530868566172110339527421083786443150171790641248666035253,421299188530868577133372619509192970314079395543913288668160107574,51428221703607707419033084490555999448174123502731832580809783,421299187329245390578409782280764279118536317349521096850449278008,51428221703620860933769062616819832611668570049908735973696569,51428221703618668681313066262442527084419495625379252074882106,1897362868479125547745085635816503856250490704311634836868366006947348034029003836,646734719150687251592119979778261302366494272224636493297988281407,666480773838541724097979609968949508426287102612239451658171589696,33649887725956128482372,421299188236494724123313667881055708490053751567846443966427735110,35422018535405177447496,3451282950033364780018185611926663545176682869667727125414263793820745,26565563408908327232586,3451289536068939175489829920658299004620263405169058912021813260100683,231611677620542276722306095980971577451641577724220147266130480627091092153421,653316737379972075760739856508490704386425215687513097321132500047,3451282942601178239618332624200913111137835647588736121832524250784848,79750578293453622529387189515196619187796046836850226748335185,151546921036939606610116493107076179026,165507384894864844945265943636241458261,35420775183421598508118,1355848463355920025909220346241205811979353,766338757474378127114341158010870917672146574886479178,3451282950033879710493268803619474900472570701707829078575822974920011,2466273990020272877568820815180,17243083781366412986741133554597006415615271960883825748785369812117064645935184553296,3109777922941762106782305297750,421300193063170959069320316286022154322805754346104557972522706330,28272909865788852138953380857052172749026306811011817560168283046722807195,231611677620542276722306095980971577587765823579725573233817696097436326339996,645089214593366045549965010595703952227974431198772870972605113757,640152700921402427423500103048031900713026223601872131382559286686,659898755609256899929359733238720106772819053989475089742742594976,671417287510505342224444517516621560347317122599616586458359309729,651671232822650869718584887325933354287524292212013628098176001442,640152700921402427423500103048031900752645141152578569054735738275,646734719150687251592119979778261302772576084615112888508130174372,28272909865788852138953380857052194529756570261196969388677555956469605797,28272909865788852138953380857052194537733074258838749672689275423354168742,79549711037921248744944444253653973932600977901602682054813095,3451282942601178239618332624151893173818320479791739790234048311240104,2519867473481620954693626939885029846286396570891941704573179086979033132090140074,231611677620542276722306095980971845311063022654639403649848727529732784956843,3451282942601178239618332624151879213029765750828537816621241569027500,1499385808448518005788143410574062609948827685931894222194513135523652526484671183083482817966,231611677620542276722306095980971889885328171500610478748015986244680850253231,12282968542810259503416470819422720900700453115172726609308682837344993963231133592788380450465200,127329866336246294567383904760283414946952578716133946571160281051241337374399876148372914,19489294688002412224991761384361700159460151782441506661756526703054899106344807835060,2416734624242149630103517406646,25962752079892577412447866098558392,6277856101522563694018695954066398872167200294143850882492,25680894312502955255230,554586463940699713231441705555049674087461063749156020950466176447,301050276248127121098188224,421300193063170959069320316286022154322773104346855764217924691393,3109777922941762106782305396162,162184314865784846490311425783475119565,421299188138474874076552711380218686498255583069506471680092841453,5338490739283155924734647396974046038891494654513995265657378169595375,3109834742898240070094595466737,10304583307029900516083010196448755,3451282946618621435967831231716819314097661033448692363146706675475959,256317067695688877284828664,1143462812023598508215474622801735038197029030423602687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 266242960145426215826661571909203863473540008717773795469503663503302414989740619449026106940727126119055717126220227351158403317978757862950871689832451812713460843119685854448064310985995395314845331198405139577494408371286213517959775642222226179697982469614099800395541721412923646759213624947173842946701915607939229248902602668235268058542874019810245025369455449134195709888105882223730214996582616691635007095661459541602259623885727705711728864809394706653990162268246928128958945643390614090504578008291501000958119925010009298206262152326512927345537070050059565349827532650024727321137056547552781620869039809487481636651879338763145220945493282260700367141413399865744206466228696055519007533031595605807152209190773283629557733588803519016562545279328042549247073897859847136815511241494799408028855016077441327982401541162074184493845168606528976052627394919355598480419042637955673375483892742504735893629869026515099834016392623626710094578603402994340032039524687951450789971745149970447013918076185321239211611022705742664126453374978700483922948743225122863761870248499723010304046528240108469825282606476094314301579843794376070024745458214455419326252026079105845589721224051576646132989341375016544237054224036731289176380785803002791173937639254504795700763563285956929576672149456484331833980472028618435214386554191392855512099033221726780627782568942982614487745561060100408879568424374504122070558103315773942065338156826668133206640053722429691112495894755751713261822121704834618508119783972013061151395700812207734646267416904390559920866429146741895642204405251357940413354314510790283402382622120667367374723019675014769843685106051501001538586558882309430273982790438115187532398017315843261865905727003335411524434791330017830140600333112188507166581921896455436387308008565622020656627070189789102524474291304512535615871758715723910735349011659855112848447034711750934449447269383743182057870826133610583461878962231228617018935056179866197008091201498879296793895540745970601080793611356804417778336420150925924004186431774340229481085080578526445182945343480477905826720087337028937996023954759977824567874397798331076178722229757017553635172426018850976683681205756331375397908744439875647919897822605894786393374762939785426228175829784049399900111849139649868755758929492352290986432957806164062601470570144789290184159658742928269922777474348238768025658140270238561926097058138628679473464499775014860876319355875850294343749626527060191186703756520642409511769773734130317602717194363219075586331753324361754485352924801990276988865835607246276621925238678170363766746607206864253827254412212459230207891954377530366724825533547886527190891784275016943680390259706906020842226055294402581397316296602513532221928353192500487485969299794725825594405594540774284071977908383132647531048493646344416819158631253866529713695612783052344288131953430070822152052414917660358596002094190602606820933506604395479570067484982792135488456680305192812445316416627437663508855036131892757886060589635842024873629147492588485702365191686873952104445107493772682461073043490645733931231622966292400432510408332162666051084661585348286026440718170492917)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1257883702847407281449993217669,51428123513141593873021471973014165671134904525409525083055750,301050276248127121098679944,301057655846588688633407115,23042055367062242984571076682065548,6277862087833448634584550802072602488060754852054016370320,309522350427393520863946385,28272909865788852138953380857052194520451081805256454473259817646273210003,25477222159454571458507925149886102,421299188138415009507896780950109182670460451459637620808497407682,4576211408288327364,6277847119135151082218759448166072885917299546449425376997,309522645665364093011076890,33059411797997385590622,297422908529495077502527328,2129510768263911259776335062937,51428123599943099117378458091535441605662212627588405290510334,3783299521305050683868794791935]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 21443066997273532986072076221676219190358199342713524342426840912639747422517470682094867801855744601845862297348731898335653546544541997077568184062061449588384053278218778868926436441416154455872500492154686469976771446069822499717302593373392350320939501619259097757897052403794888104372563925926805137687694908470634697330384778363756215793672718956760668117262556347755836969124236808930220527857175826647026269566763883501959609318642979833353424382866677009053352625775074693868169274621370088992404862147351101791988537389804889102048799678860323174736572228444882516608232294667889937716990157374880722286241504764364631052765817596318894922665040257317456967372716481191155876021755381800180259442957718461250073961915866458115087075273918200164211112089231705856984889551769151091703595621078674824104362415820310251198219870729590180374219286538668443546804893470344427277342442714353007579704352557202052129202078038128898093785944994716488937566468074722539608420789642668785199356476414500705370185837216782343731825551223872092573851492826788949887189210012064042186231686307879444790524570221128657781362524052903552572913843469958321266906035491565760212073914210209695524749986967946277261207726498959043906255607564035415584368017048162223907446662409876853728185945947651414844843628379245749508046187673474357537623692277491799387608489073662388120028143185688215454762958301224750327020705501152669278974296732492964179486172419820548743317635282226090546648130041657030636194942005325919201043583613734826862578623091870274580114381091897969291433791100438186817247769753863637341380586943536446458685100704214747138973643411444566867138131326819070836286514873193041777643933699186095672215087221779588230530703677782976296497526923858944038053757879259179996675555329103025011466973469466671526537520949928377721352358668200218512424213556415029463872715019060834436922753038395540053351003381537039049851646755204353961239806812044015020877384592670011890282050419123366225631403712721193930411671283400988844911494778343317080663201515160381403252774226538434643161223970903627990006133421125650902612704859771254689393060477981633172415743379370778344890579177320113151280814070680916282595025261768365088896644744188753159960649293099943949595542575608515280489899257300886875322236657158434147254639733277800979451997321758406245257921958838314971840372732984554267125360324425066767363440382023502939509106173768100336014217041046073840530419268246312700125937172341713797406005045975206358709785362026433290693527631003219241122131895636533066906905601982095132887558471100418772038366439406510735347706157763825912517994367935255377987667047733651297116789282533912510202052109744955023677905044214524982317188807673470821786386759356825026359913320631342398601866748398354285358497300936879102781073870454607114535827831470114134945774298054788156149773334665357689933931129480458371072526589)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [19797889998264751588655474400471040,28272990846016885961414174393143548606909914478161573843002584548590397444,51428123567026429025821970916201368884379418630174954476185608,36750202129710532732938,309522645737445873887750155,31879811257309774587916,309522645737445874961623053,37634672962161467303950,499300237109910068563388431,301058836402119036642306064,379611415068972046080714769,3644649025913053013596536547346,4090307440055771812398194141204,20203538195173783657722684865161238,85080896313541645765783302704748046359,253908023169185268706937721962045548568,165507384894864844945265943631678056473,183030494195375733128435474923591627188020733798344602032578041766877583229872111726012442,15543196574248815254807605561558034051141136934221402137910711817732775467382461081629,25962752021863399948954746429089822,153552027870888401300793375,51428123564023773198274560600001682423790083832441240994883662,5174360963117194438887455758878790776087783533,51428123453277025217091033223041587435100885398051161470052604,309521759861331986184186109,3783299521305122719464814520575,31731660751601301825794,51428123567026429025843752312214879502322073384299427261229317,421299188236494724123313667885043392497215551768722200102037268743,6277847121326288381175794381681666766057077795549650790665,24339961197672090489566136931363086,231611678321553552240810398792174098034368844302734541784231591009283161893135,309521760077504773130823952,421299188261089491161027510667353950035531561500660161657357379858,421299187329245390578409814945877418076699460745905170656663611668,3451289536068939175489829876045917577975484085624007583437401369782553,1897366487975913980685945043717183769679422318891202058554441387555700876619196704,231612341010570326179166268615105166211386733072068880956580226837929542986029,421299992196023181749843862997694868654054339488256732808377968985,421299992245125904820444933105520726060944426192582786002159839580,1556422815785883616203659889849525198458268804243365185114811152992631609901954212136752163165,51428123599958080668832520601226406879710011229605763436423519,309522645683363088961087840,3451282953047575221220916776398244570409143366396632156351532381415782,3109849254287756101743765596520,15543226269498687289327823667336534119310827482864001622376165962586621326774355536233,421299992196062092769436160956988068754894103280638610757026326914,51428221703612457299354409925040161423880451422545714361575812,421300193161421285001463520150595670310138429888606180224665397688,573442738585053874951916186996253379147442884878650779437808789453272950038887917049269668136659087960510,573444381059212729619231451410891986277886993315732914268669167243448087972663583337999592312677883193855]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 354741452441748415104053872153627808792361430641548029295688597802320290344336084695457245225730432088871475897767278506956690643938874618618482731532166985616512243332569042550145443732663011382688592303405320873455691127418488859198934704846687923723192039382351472636575409283637383836828013231428723885704027735425940495362010781410708993650741089349135776139604944272328701419240541457481941618756164663679795658727307780072290086568264640015436518901758227992434100538551726077631102823536186407812884089313852640460096917261542475956097595149980209092454384471276453804902643634516575226001967908730072837819274740694887971068196583844756897249203837075461399377089052497000035790967779759583469394773488837253306814805996887247362730429238388276436072124940889058935428334275864836703357542102673530196852122668425832885755790926118329597898203297655866628782723622087491496642187213936984848284669452880044369791214415023100982225861381041079988939424923703430359051664962666459928081065775054708868350157395010732650404575312715680467110234845286574607389570023195188549285496017457874260778700998351842022594560872399637144715611704106814735486150460792533554125306428874878813510102498879466312854753648207266858282691117786876909689530780313506599353427314278102318663720821988124363959888893160607319555404363534683479883026921146922343353293890439130081471168732366818708514386567736519508240984516337179065556633826908175624117659140036594273725729459995164577196309384749044678137114817909604878269077529832206754012643767022630095451558683729569068817112659994706339158765826080123471719492785101543857423109240390313011447914929569319982938278735474862626135509988749336248518712799374041127091086089582892640861924958919285914884164007183814642279243612171029344263961171261581925781646607438596025166806162647058072544470654551451889386924845323940317845519308632708611176792053032108450904856993542663802698160735547784158623191354177826171150633310531897155336721208156205404877368869848656875321071061077329808237471784830216746849775102421911549926330287259236715857265062293808271496539996990564207365611429783671288235875481221409121527793170200547798865378629254501033184058488011180342037716559925974932150652975936547509167754174681024613840684370191607768846467330616735762969066171559734559239984571403518895285357549633236856236520349859679404878539149014188310554057373916366707786688478853813057730883432202812921545899579214474654557995516528519926781324221643258362231155988223855114350800431328840419252679140190088574599957137518219490010134491552412225067254814978717588888973326485457552154702030595994726744746042653261925062479073024515596793965422909522260655602717080590971173374080186983127129723541784192150805436735284791928674894629767808666512320581280685645307264687200505956011594727845149663750000330684493999954242979419253176794091695943360081327551497878511634897517939660864714438284298696449114837217666405548228967629946428940915495387427246559529469286450803638883974982744577846)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [421299992196071084293062846857085632887169970991271026013183584781,3644650234838872560057064106513,1548274671880931053264069091831664723229749435391803720091087450964273780764395665148210850338,51428123567027525731891125651199733945875285685421568366127652,36749301304219056876078,51428123576011376341165676286459030895653713952543308719761968,4817527259872215459177427962882503084426275382,3451282942601178239618333204036627809371198954519992004584733374589496,51428123567027524795238047911959088672241502507554017633020477,277154422952948692408208216586257214016,304684727318210715407624772,304675872178458608581356101,275668145761621463546243655,421299188677973167568410663306552294047262091272691993262477453898,421299188653444267121558693344482914471744066572962248316578343508,2535609510633466722034417904214,51428123567030448913571749045281126447826464432647772279056983,421299187844175865661646120136666084707168650785075698285950184025,81091670744159159619976816494625860189,85080734004695224972547160525899836000,309521760131495187268282980,28272909944773874408442242630563320935355798485792604018822902504500406963,6277847118768303682144136830381624597644961444823458294483,28272990846016885814294601008516580873605681668047059499320609163032046296,20771683422316459934362984196909786,3451282950033879710493268803619474901283985931737431366802674983807708,51428123453277025217091037875826350521253609909801217176808162,6277862087833448634584550802072602488060754852054016371430,85080733776914257448889236381496027879,301056770294751575146146539,421299188236494724123313673330891545943025834918348566052989741809,25477222159469181387929283889900299,20771653708118112554215853598092054,104176360730474040229093045071777064337237614920028816717200365147766926201928761454102229336422099749,3763492480381408793662777600807,51428123453277025217091033222554769963925732581271483884251944,51428221709610095178790766941307961782143738750574475277675305,421299187844175865661646120145306553517025840262197715994485369644,2535602259293131190784249080622,1897362867043211755894534209160526286436818301599838193598013774998212268788722481,1372167394161502905825408445304825925380916,189993019505112746118610826397647118952425391142988914197854971099801054388784923367353141,2379064292969381466974324042512475282989316387530669895994611771750664106339642166,18499786111760451003080585176001338,1393966072005861603024132571674604741929787,28272909865788852138953380857052297990884264617054420243745202205080070990,28272909951363325412820585420934514567133639488243336828020268655642061648,308312834077754950122187602,85080896432389933723465926091082083288,6277847114748995751742500073143343163300840032252732550120,28272909928326261021776569103547938349933544326485820118023470844591647729,51428123453277025217091033222717068856045128896446488109820914,51428123453277025217091033222717068856045128896446488109820915,231611677620542276722306095980969748757866861355048659978624560603539404106741,51428123593972136051336539931446971503010491600884899909643254,281713662087026933195385847,51428123576012106110729773601616241181358801838832686208035832,51428221703602957360294906437026325160321804373595742668762105,6277847113287672542153250887117806474958900121113711258618,275661653210269060995623931,37487819466748268162044,25680894418060366621693,421300393930537239652766002178059211348411661907332160040702225406,421299188653444259448496680505289298173244929441387345081262844927]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 158033577413466823141152987025699057915750686436639586926666100692313225122944466545535869203155852376966260003364185067355794187134404760176075609938682750252431568372709763015136644821163290893655462003844924367136870526290580904890794586322846743038286023460873510777303071627177862142538443972581002906758501340395121731455303374097735422939795547829804126956725971227898545902210149181456508256251379733561136992992509463327499702186486968704134996307499834673963839331334997659378291295560215929058902320001402124868160034176027947764149221005288571651416550943777226064339136091114221675637815666995958482078871612448484300834450534414585820319804008563365581528116133150405855307219463737465080523637634610111348390247731205564859564241667925602226037053720691413927976050625877089758223008802876001538097506609994993328222055818399747021426552088830418297207367086144949429907490255993535432891012776300731948538326111537068796164139240265361399157109966887204208922492525087102641390182058892423695966242370948945369085305674352883644684832248061456459959691420933751761675574828301187851325555191123761353143516936885163930288115054818840868050691678803226415606571815469196647139400875510580724583081785461718972592726733171333068951709984791644727291974113966656797164391042784220764605703317412424675557812792009407716034851426226445459598002850084201436345484908947126951534349377172790981468012508683242957036164094430095829492897432183905819583026614520931630587548287502663206162335000283100676577043622431754863881355545597947403278922233601519970984747109348490177456547965193073710447441305604601377778394342484404495672914233680553691343289423336457108930301173599717157184948081035961199785833500007123837834470682358093212758204729037771481950703072156227597976727994492633189326064799356223086333049418282011215047124600969076140329157881689342059270992061989223774391277536664215615649029331819922456601849433803814587053596505436443797981128761627508498660724387884452781754489977415430550593602948141634662313085728770536994617911865998937766401114462499942595095112063013667462572822170072520635026358894504746020257030122583842209566218856777639345293496112251079403216748403395642297773368086641330709193641390880468231799749353548791111420517435750093141098345286986810745738058985010971890204283271829290511046443534382627808002819948824433025272321547040163458876585917894292185601715253786620770368389496397839889772623596339696113948915134858116933221928407502443170320331956593853404046250538782546210857825629885367953359942817969169149124056359608679911946386337832579707232936796540541220115819782182634243573943706795749667138614696850322807007298521485464947798816207538499939864692927173596904153181570642805316409043719930694773190295878732106101166256614071336289534616042377191326100329640800339471992113013991442049194760984674825295599108225340683331951567875465374268380313500146086632625745283776128431011818062347935261173311815566923562064381371866630034951289859448208306554302155462522102863453053347482319718370500020150364714150912843873511381175528454370134260)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [24794459805046875270144,1742361375101885261485782379882252998781956,28272909865788852138953380857052314333744420181239776210600944391414524933,304674101291027532464008198,51428123593972136185141011122630710352224801236775068945525768,51428123576005894728771117264213875520819757635999148494728202,20771683422307752566704254169951243,3451282953449383283092159848187868764708297619659153731509045859101710,288967659726609860668206096,421299188653333511238835437358513783792964335089498629606717959188,297422760919493896913398806,3451292827882920598686240973286017705001107264386734759771917989620763,1897368297558592138397043864299616736451055303572330427394636339811738063526079521,70000534785044465545214222994394558074000962681974443135119403992462549455455688956555802953519115304,797434986351208715273811925221285829996698328809004993733718380339643563027406050460353679529349537672237,26043881732821378235887833511898215,1897362863067482330909131538276126106757752579838989919900628802440061753695841422,421299188211974795469459446151309839973640229587645507095657098482,51428221703615014927219739005147146632622329770530704995560704,207399332779455278594049205082785848337978404770392533500394972396961816675496373519297801,256317068920709759519993099,28272909926673324277908976167438599108367295063135754623846044728753564943,28272909926673324326954820882113609652792283074780211144965055754810600720,33832327020623619624602995055176977,421300393930525267031352987420688510505092756030935981026043669783,824308095568573995529633580709209705496778579154058879678093449848915324548068960113711523828377374502238,421299188138415009507896780950109182670426592534569212429019819366,3109858921414632362676747087250,35340392578516916487423838705287913610974114101868983296269469154234248600,421299188138415009507896780950109182670354056099912563951154408921,28272950399510044867811059368286065508402831220341949262909031591879552474,421299791328659894321751430795499069032120058748481279261838061020,156175039429277107541790060186086468170342857312597550304427020780462291552154335565721076,35340392578516916487423838705287913610974114101868983296269469154234248698,55319407465541082994915927534578862730978390765424026188280091344770080073885942814496521432105504410136799161855]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 69923217668332381404011377849002689390576309399728870751145541778798938966897906906661382477110910498180417108530019925634380959960890682961756658772702831907290695699458105490560176363961269041302088336579729962940699021964790824701474899051116760986465126836673584697164151860856327784909196383760301324745960940198223504516913492751473606927288896397370295363579070740445484340963132226603348223672663949958165726805841919379680918812062518848438781088746581963873835200298718378123343434669749656662240489339522927811328135695191715613418484674606737016372671502214295707415739668668906126304435104492637098876320041314939165968551063361070661826221831145787634483405822355475895011268774340469185099457936704870107419638360124207443931818882486205153578949648674727349633003632499396385259060689477487949695906101167188951558147501721924427321807419892270512405715802535980559981686303183663683797567938229893490313180263300047665745930109164144923065714929045806267220987578959220300128710460033636888079985823415739852405070796400154186963192860274507333988540751521136167374189082858010599763452813854401575188119650950420522129807971265359948293097501659979193282061677222567167438563049126766726464758773189115629114458700568278672949107652277240785875623446215733154961429145013910121597041656450039376385007050265419898446127713962718806034469819834893704780763894762710023294981458609314050941494308174906687898226141783897374136058679734718747862237296061196118964549207549094527672130180578879123989594348995279591636731065898498492610753801504890541660107441384898831873807714567992465037146158566901650784815973678991493533369794012821071681799875939758938162323343408612471475400273661259741262191662691629529532262125429789977112592937895756951394947041604716205886789618271985374383591902383508803062054848029167789391314950605291183175203926192843183163241386569805964928033460881277233701595072692146306736700313064596159428277636428637821273792820248755909114197792394854973533123842746410315663578286774765443972393825449581649107434681343411719428927720608541059554937889551334141821972686699803028795725269253303959116600992847378677475229439130082891225036250172494203940169156802591196448375169664843470621924465896931805825062390399684160966404246581705027762999804113386207066211699670933177686259741204323232864347526056175617500139682305018457015311550197263367165826821457186905664200988706296681802795067329169151093809343733009189261201406494005437878012990428099831621602533835580777084284739038089231366284730252776116525088796238446420861184850452743125469993598529272846310528663702239766844675683076519356188489212460080212859014722827603597455427724838932082111061417902109871356280062946143768432049926071797004486092463837439704916101428129893756838101408163384523368769675854799683869381159412994310956294691660899739420158868879235260738479605785068396356866932872836003517190405315544920888636993207318778202)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3060848114398362219712550581845619752892041881563435049092080226583895565705064043,189993019505112746118610826397647118949431504860483369408193774577187845438191259985227384,6277847113287672542153250887246566752647668959199078821659,1897368297558592138395035093568795950294771661642515381042995093132983639055707934,421299188604404402140788237037822193304435041616119749348120506145,51428197183674303506073172703473910615608231102897866046091107,6277847101230105617320683821229289278516593619564063797133,6277847114749174179484153805450251585363951978855011364782,3451282947622957713629700154001332332095239542537979603203952317738981,6277847101230105617320683821229289285452677482075206365169,70000534780959946525911848301250478314101701677177792050990041986281517832226885098833480708590055423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 905923930653190271480978725415872521092725947124626222437853815486520582697841549898922418360063889404120145238708464152352013954109252366779750008603967888490175480515400890404499342014076325481026272280889239529330459670003860072297344350684100023275704506369594507768598932525802736805764763631384810851083395213585478385660035826522115258673536913680822416832918940470736763444687526974926330813649280643091373604185971738308533596296030116985915157469567963546899871720611122277255344742577646685256702856682095838319239566770751145187259158264011110566085411350841859746775021767544992631112014389981903161445701740552218030276745337538867137372903572658295939586891804334547359312546298692479969583430538234299198113729102551367730940070341579110874278799016832630168710220552024290505147953152824593573767455964291403884104814370291335737787483909236996082742965949050334189766772379655917368593368211307113653547440358050601683017041361565854280998186278591912211568841285021050389953088429520702225001508866958311716366711449483566783686298038514579964264154131415585465776653615321126434079922123128537453475027181558838636398147313507274611982761690390665914646176549147290324875672261638751716909400983909135567100585557732654051865231415946191889146975633364321168158651540215778364244287649707582633175599830184934720458168077344543892806055706753641512015265862729270783484870004116887991215285016038289679582552309512763621947507195006932028072436425510829148038726798398862004593716884246046762474979781483890193360625044087776410476123284187389856531916958462355918853015305057367934680171281804479362991790586947920255774294187752608038651617582209765706369077047845531808128161425950295430327057537439710810224112102263140852792024674270941703801445718958121536305689896878034419223282329845612918898098823621287327259889613415474993815171302316191439539161360121078568978584114691289648803218007000614299111665343680293802514710875114952728479968692115557263499191733398005267434248910481141345579081258711023925792248110988758617159404537438645983468786571204371056599312194315343278962549341532870116954307522410018015844453142349587059795530393816302301768106170264749736065997510707245565114350049254573183875934804576815487320893215980808800234671414188424923145475953496838892547380930052960275613520477463562067517226289716142215341321121659841876401359085213374809493257697078935145062551076119244507697174390646964661987258152750844307584933180537391278268869825680740065905394460796376038555062310514970913080703745808218382895964182569409789709487466565676273806086087430110738550231962323264026994297447631009559891856627730969970592810166477432162038863243050534643187475001122780932529791587084366490529347336317965652839867977657370093368009722150508858575131303800064261782253968328811210649577)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766338757474378127114341286771153476381420119575670885,421300393930537251710332927009961582257965297187756122243815354525,766338757474378127114341158010868851528719529239556461,6277847101230105617320682766425037631723270381334273372526,421299188113895080854042559215711016238056651225560849860044697968,766338757474378127114341158010868851528719523065540978,766338757474378127114341227350031590683166924417708505,3451289536068939175489829876040470401648757500376847782104369028051455]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1456710837308509077310899334358031206604433159459687493044878735380944319762282289446127737938781218862913545646711481609914922869668436979470168492569751851919453825252586604049843637287253435341406198322175257969152212674566088222288010495637800371986632774085669881953730660280070817734668902673354120274548341122898710162826023940415493858540584277400645039098647055063572369118968733722039344987547667929461060502905744668150239082705698833419017394658896348676772579514744601792267946864696346915223230644256589887865722522709366963251571270897796854793739742708166711110180716974648455407881286249898123442301922453507850458802350354352735981112493049143165008594036778923169769414163283674250835715889751387049909212947010340060382280248721266879648287069931476907962986156749667399658563800829760489702059853599873576732908060932977119382718197524597962011080317307680174764809816903887394274426750913972590992628253774576517120301658065796411511304867860208851242631121672299975365019770947205406603954038455212978662390392901113175183846080667318418591458699233243267822399357074152540014298139529664222657300204119392766091015545694808305297800301506384321745922471643383660263111404583316720408320192669063746742513904536373156096990855157992006768889220168733808834488242986383898210960690012053596880274571237379243789884494131951571945581555614810070731163507248926635119963455516393847024201043392897968890867426563467345339446493618281413758590451535501091239994528267061413773025716844989042210388882591838753735354691312283572002394405320997586622880594123324192471712230960879813451014373483658840910617571561217525011231074351624525092268211133880523105030922609438576411213786801242980512590042648595375620483220196732262151546329481137712917559853153666878912695377441733778903732993752890818947867323390487564301105673123724571206768271066965742979820245083262341151844962301021019199268895719843255468387250792862547697496485384348568431588464733210034874580328349363836700522195797343827922224476320552629637896848935471402166449520242477276527011875772301275651060560597920248408894145785581040018914207038473063924183618436451189399642879178510422303018329795900475699932856191102574275144714300042248951994148748425974190473952163156890002817680905657545211242523049409530312857827859633871425837811288510571815756332358050866630171203170710942078631183354118005035611889977086577869830072809678679140800464017986722673150967204209518602962951045393177540243039507428670619687040783310560037472649716926700849568455463913519464702936440539160262450724462926838597637549721307058261226548801155647843986526775489074998740623508103366631777538446176462437142473278729476678871155327247339523889061417015901054544379424688243088717588115915496068729588238952939921259313729786416931581899517528690253001624358007333453050426304341121421741960314703679606227272)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93547211605759048720012348389998639102626894885437]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 62 s17 12800 (Replay.Compact.unpack 62 12800 85969072987924077219386032216889295365264563040452772697127803330093225145571813971461440906346069126517332831632375757356125709253132883570703835220470093539900235586332456743547688547497046165983337343129960633442235379084290935877831884032220631563010770423229185571235322141885732074763995174720413672519730100402670275239799867236)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207097393976094737451795312161484896251795983044250769031168 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 12861
  rw [show get s18 12861 = 116696714934482728207097393976094737451795312161484896251795983044250769031168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728207097393976094737451795312161484896251795983044250769031168 : Nat).testBit i → i=29 ∨ i=57 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207097393976094737451795312161484896251795983044250769031168 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207097393976094737451795312161484896251795983044250769031168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207097393976094737451795312161484896251795983044250769031168 : Nat).testBit i.val → i.val=29 ∨ i.val=57 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
