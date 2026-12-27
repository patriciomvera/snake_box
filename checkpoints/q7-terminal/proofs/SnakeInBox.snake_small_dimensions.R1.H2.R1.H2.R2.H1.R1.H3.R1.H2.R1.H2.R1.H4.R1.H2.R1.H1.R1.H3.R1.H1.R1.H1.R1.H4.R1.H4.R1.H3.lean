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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 2348900355)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 20341569134595)))))) (.fork (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 40133315338245) (leaf 79791760605869319544422404))))) (.fork (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110512261111941)))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (.fork (leaf 110512261243017) (leaf 7379382255801213173892)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 24740957888517)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95117487743109) (.fork (leaf 112711552868493) (leaf 112711552835717)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028)) (.fork (leaf 7527046286980775231620) (leaf 1171471))) (.fork (.fork (leaf 25840603766799) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759))))) (.fork (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 18143082831885)))) (.fork (.fork (leaf 26939175854093) (leaf 44533509398541)) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417992841)) (.fork (leaf 114908697059465) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (.fork (leaf 7674638256168252833928) (leaf 1204243))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 98416291111043)))) (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29139004465171) (leaf 46731190509587))) (.fork (.fork (leaf 46731190542357) (leaf 29139004465157)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840614172431630340))))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136283269)) (.fork (leaf 7822122132367603810436) (.fork (leaf 7822230220957683957892) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140563) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019))))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (leaf 31337759301653)) (.fork (leaf 48932092846103) (.fork (leaf 84628054144109948558278664) (leaf 84122774184073)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88520954912905) (leaf 119307817394325)) (.fork (leaf 119307817394313) (leaf 119309428072601))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 32437539397651)))) (.fork (.fork (leaf 50031738724379) (leaf 32437673615379)) (.fork (leaf 50031738740763) (.fork (leaf 120407194820755) (leaf 6862900449933387776138)))))) (.fork (.fork (.fork (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 15944730714125)))) (.fork (.fork (leaf 51129237069837) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165851) (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014166282395) (leaf 88521357582479)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122608365609119) (leaf 122608365592719)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 18144022470681) (leaf 18144022470673)) (.fork (leaf 35736342749213) (.fork (leaf 53328528793629) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 18143888220177)))))) (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (.fork (leaf 53328528777233) (leaf 53330676293661)))) (.fork (.fork (leaf 35736342700049) (leaf 53330676293649)) (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (leaf 123705863905425) (leaf 7084274890716363292816)) (.fork (leaf 8265006124671624773776) (.fork (leaf 23641983311875) (leaf 23642117529603)))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 98417364983939) (leaf 94019452690563)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98417767637123) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 55528357404707) (leaf 55528894341157)) (.fork (leaf 55528357404677) (.fork (leaf 88253503491431971867082756) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 95119098552483) (leaf 99517145063587)) (.fork (leaf 125905424130211) (.fork (leaf 99517413499043) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))))) (.fork (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (.fork (leaf 125906229436549) (leaf 1368103)))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 96218610196643)) (.fork (leaf 100616656707747) (.fork (leaf 127004935774371) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 127005338427555) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 1384489) (leaf 97318121824421)) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 97318121824393)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104984289447) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 97318121808009))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 32438747504683) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (leaf 32438747488291)) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))))) (.fork (.fork (.fork (.fork (leaf 129204361732267) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (leaf 26941055131685) (leaf 26941055131661)) (.fork (leaf 59926672416811) (.fork (leaf 24741897609229) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739125925) (leaf 130304007577765)))) (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349391))) (.fork (.fork (leaf 61026184060971) (leaf 61026184060943)) (.fork (leaf 61026049810447) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221931) (.fork (leaf 131403384971431) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62126769446929))))) (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 97318524493969) (.fork (leaf 132503030849705) (leaf 132503030849681)))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 8855301943827497320592)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225878437923) (leaf 63225878437907))) (.fork (.fork (leaf 133602945179827) (leaf 133602810945699)) (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411))))) (.fork (.fork (.fork (leaf 1482805) (leaf 31339638464533)) (.fork (leaf 93091568025196665124454420) (.fork (leaf 99517816152213) (leaf 134702322458773)))) (.fork (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015642841255) (.fork (leaf 135802505322663) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))))) (.fork (.fork (.fork (leaf 1515577) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 66524279119897) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 101717107875993) (leaf 101716973658265))) (.fork (.fork (leaf 33539064422427) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 35738222026805)) (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931)))) (.fork (.fork (leaf 33539064504365) (leaf 33539064504349)) (.fork (leaf 68723570860085) (.fork (leaf 33539064438813) (leaf 68723570860077)))))) (.fork (.fork (.fork (.fork (leaf 68723570860061) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (.fork (leaf 1564735) (leaf 35738356244527))))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 69823350956091)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))) (.fork (.fork (leaf 34638576082975) (leaf 69823216705583)) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015642808479)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 9371810785588751483038) (leaf 35738356228145))) (.fork (.fork (leaf 35738222010417) (leaf 70922862567481)) (.fork (leaf 35737953509409) (.fork (leaf 70922862534705) (leaf 70922862534689))))) (.fork (.fork (.fork (leaf 96718788228421268288176160) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55531042054213) (leaf 55531042086981)))) (.fork (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 125908377215173)))))) (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 8412670172896167502018) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 57729259987013) (leaf 48933703852103))) (.fork (.fork (leaf 57729796874311) (leaf 44535120453641)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271)))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096)))))) (.fork (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 6107537483) (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772278987))))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (leaf 44535388921925) (leaf 44535388921869)) (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 59929625469003)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 114912724082885)) (.fork (leaf 121510062301387) (leaf 130306155323595))) (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963))))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087)))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 53331750395977)) (.fork (leaf 62128917192781) (.fork (leaf 62127843418129) (leaf 62128917192777)))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (.fork (leaf 123709085556937) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132506252353741) (leaf 123709085556881)) (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8265082710607389065360) (.fork (leaf 8855378520966094717072) (leaf 63227757764691)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51132995510293)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))))) (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367)))) (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (leaf 66526963769431)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 9150593986187843240136) (.fork (leaf 9150593986187843240088) (leaf 9150593986187708924056)))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)))))) (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (.fork (leaf 51133398294557) (leaf 68725718605853))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (.fork (leaf 68725987057693) (leaf 68725718556749)))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 123709890978005)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 1826911) (leaf 69825498701915))))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 140202833862875) (leaf 123710025195679)))))) (.fork (.fork (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (.fork (leaf 9371954918370892693662) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690018385) (.fork (leaf 53332689952801) (leaf 106390194929471084095537184)))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (.fork (leaf 123710025212065) (leaf 123709890896033)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304))) (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606166782115) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 1876069) (leaf 57731139264581)) (.fork (leaf 59930430971941) (.fork (leaf 57731139018789) (leaf 107598678076773038304280644)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 128108608643271)))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 108807751488355205487591464) (leaf 132506789404901)) (.fork (leaf 128108608659625) (.fork (leaf 132506789404841) (leaf 132506789388489)))) (.fork (.fork (leaf 132506789388457) (leaf 128108474212521)) (.fork (leaf 132506789159081) (.fork (leaf 9150666052579048063176) (leaf 1925227)))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (.fork (leaf 131407411765419) (leaf 129207851638955))))) (.fork (.fork (.fork (leaf 138004481532075) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (.fork (leaf 68727060930661) (leaf 62129722662989)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (.fork (leaf 110016824881924623630630988) (leaf 110016382146554406048989228))))) (.fork (.fork (.fork (leaf 110016824881924623630434348) (leaf 132507057873125)) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639725)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 139104127393965) (leaf 9298240007368016167084)))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298240007368015970476)) (.fork (leaf 9298226494919463764140) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897071) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (.fork (leaf 140203773485231) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762097385646) (.fork (leaf 9372022478413690945710) (leaf 1974385)))) (.fork (.fork (leaf 62129856913457) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))))) (.fork (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107185) (leaf 132507192074449)))) (.fork (.fork (leaf 132507192074417) (leaf 132507191877809)) (.fork (leaf 132507057856721) (.fork (leaf 132507057660081) (leaf 9445818464107210014928))))) (.fork (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679251)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))) (.fork (.fork (leaf 2023543) (leaf 69827109511283)) (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (leaf 135805995245751) (leaf 70926621139001)) (.fork (leaf 70926621024313) (.fork (leaf 70926620893241) (leaf 66527500640313)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068443) (leaf 68727732068411)))) (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))) (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 140204578824383) (.fork (leaf 140204310388927) (leaf 9445881521099734106334)))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))))) (.fork (.fork (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969))))) (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (leaf 70926889394241) (leaf 70926621089889)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (.fork (leaf 3293443) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))) (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3326217) (.fork (leaf 3162383) (leaf 3211535)))))) (.fork (.fork (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3375377) (leaf 3457297))) (.fork (.fork (leaf 3490067) (leaf 3277077)) (.fork (leaf 3162391) (.fork (leaf 3211543) (leaf 3227927))))) (.fork (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3424537) (.fork (leaf 3375389) (leaf 3391773)))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473695) (leaf 3490079)) (.fork (leaf 3522847) (leaf 3457315))) (.fork (.fork (leaf 3178789) (leaf 3309861)) (.fork (leaf 3211559) (.fork (leaf 3227943) (leaf 3309863))))) (.fork (.fork (.fork (leaf 3326247) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (.fork (leaf 3522861) (leaf 3359023)))))) (.fork (.fork (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (.fork (leaf 3506479) (leaf 3522863)))) (.fork (.fork (leaf 3375413) (leaf 3391797)) (.fork (leaf 3424565) (.fork (leaf 3506485) (leaf 3178809))))) (.fork (.fork (.fork (leaf 3211577) (leaf 3326265)) (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955)))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3342661) (.fork (leaf 3162439) (leaf 3211591))))) (.fork (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3244369) (.fork (leaf 3391829) (leaf 3424597)))))) (.fork (.fork (.fork (.fork (leaf 3178841) (leaf 3539291)) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3244383)))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3375457) (.fork (leaf 3408225) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3539301) (leaf 3424615)) (.fork (leaf 3211625) (.fork (leaf 3457387) (leaf 3178861)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3342703) (leaf 3375473))) (.fork (.fork (leaf 3408241) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3506545) (leaf 3539313))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557)))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138695)))) (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11543085063) (leaf 11543830572))) (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 1105999))))) (.fork (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552)))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (.fork (leaf 16107233392) (leaf 16643981319)))))) (.fork (.fork (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 1138767) (.fork (leaf 1695883) (leaf 14227767307)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228217940) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 16643981323) (leaf 16644137080))))) (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (.fork (leaf 17046790270) (leaf 83572547584016)))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 9664323600)))))) (.fork (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 123154966773776) (.fork (leaf 125353990062096) (leaf 131951059927056)))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 10201194520) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139648178307096) (leaf 94568603549726)) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206))))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 136350046027806)) (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 95669054717996)))) (.fork (.fork (leaf 98967589650476) (leaf 11543371820)) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 136350985551916) (.fork (leaf 138550008840236) (leaf 139649520484396)))) (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15033172047) (.fork (leaf 15034081376) (leaf 15301640271))))) (.fork (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))) (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (.fork (leaf 17047347326) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),(m.upC 5 0 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 37] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 0 [6, 5, 23] (by decide)),(m.upC 7 0 [5, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 41] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.upC 11 0 [10, 9, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 43] (by decide)),(m.upC 11 1 [15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 9] (by decide)),⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 16 1 [20, 24, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 23, 51] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [23, 6, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 28 0 [29, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 13] (by decide)),⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 27, 23] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 15] (by decide)),⟨(m.upC 31 0 [27, 23, 63] (by decide)),(m.upC 31 0 [27, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 37, 41] (by decide)),⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.upC 36 0 [37, 44] (by decide)),⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 46] (by decide)),⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),⟨(m.upC 49 0 [51, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 0 [52, 55, 61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 22] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 0 [58, 63, 27] (by decide))⟩,⟨(m.upC 59 0 [63, 51, 27] (by decide)),⟨(m.upC 59 0 [63, 43, 27] (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 62 1 [60, 54, 30] (by decide)),⟨(m.upC 62 1 [58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 6 0 (by decide)),(m.bitC 6 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 0 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 3 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 14 5 (by decide)),(m.bitC 16 3 (by decide))⟩⟩,⟨⟨(m.bitC 17 0 (by decide)),(m.bitC 17 4 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 27 1 (by decide)),(m.bitC 27 5 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 43 0 (by decide)),(m.bitC 44 5 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 2 (by decide))⟩,⟨(m.bitC 51 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 53 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩⟩,⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩,⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 59 0 (by decide)),⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,9395605507,36243148804,37316890629,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,28589718409229,81366276542478,46182978195471,81367350284304,151736094461969,81369497767954,151738241945619,151742536912916,310099059052565,327691245096982,362875617185815,433244361363480,327692318838809,433245435105306,362878838411291,433247582588956,433251877556253,59379802542112,332092513292321,340888606314530,393665164447779,464033908625444,340889143185445,464034445496358,393666775060519,464035519238184,94567933251625,94568470122538,367281180872747,376077273894956,393669459939373,376077810765870,393671070552111,499224186818608,19596021809,23354118194,27649085491,55572729909,57720213558,62015180855,53959954488,57720410169,62015377466,62015639611,62013018172,178140481753150,230917039886399,195734815412288,230919187501121,178140479787074,230921334984771,195732665831492,230917037920325,477242008440902,442056560644168,477244156055625,512428528144458,459649820430411,512430675628108,477242006474829,512426378563662,24430153807,28722958416,398961164933269543421546578,55572861011,58794086484,63089053781,55033827414,63089119319,63089512536,63086891097,34536232497912903700571,178141555495004,178141553659997,204529834561630,169343313154143,239718501879904,204529832726625,459650896138338,486040249208931,521224621297764,459650894303333,486039175204966,521223547293799,450852653797480,521227842523241,486039173369962,521223545458795,21745864813,25503961199,29798928497,21206896755,59867893877,64162861175,55570829433,32174977212080062009466,208931102888059,208930563919996,477245766996093,490440443531390,543217001664639,477245765030016,472846644777089,490439904563330,208932176760963,204533591281796,208931637792901,490441517404294,486042933760135,486042931925128,490440978436233,552013629591690,34536448719079703908491,244119770468492,230925091967117,244119231500430,512434434576527,525629111111824,543221297156241,512434432610450,525628574109843,543222907768980,525628572143765,244120844341398,239722258862231,244120305373336,525630184984729,521231599505562,525629647851675,552019000922268,525629646016669,516831405510814,552017925083295,33021399201,31409672354,31408623779,33021464740,31947067557,31946543270,31945494695,33020809384,33020285097,33019236522,26576785579,22281818284,66311590061,67385331886,65774129327,65773605040,65772556465,67385397426,66311000243,66310475956,66309427381,67384742070,67383169207,60941766840,60940718265,56645750970,302267762492004626020765883,274910391472316,266113224183997,266113223659710,266113222611135,274909317206208,274909316681921,274909315633346,257312835670211,257312834621636,257308539654341,556418657849542,556418657325255,556418656276680,538822176313545,538822175264970,538817880297675,279308438048972,266113761120461,266113760596174,279307900653775,279307900129488,560817241297105,560817240772818,560817239724243,543220758712532,543216463745237,279309511921878,274910927491287,274910926442712,279308972953817,270508584964314,270504289997019,560818852565212,556420268658909,556420268134622,560818315170015,560818314645728,379611858025047785011482850,290175846307156131593326820,35421892403824187412711,2416744297419774144179768430824,295012731564574974149791978,164844231180928110042057451347925373176,295005647204103767823323387,218841991844292096164040960,3367337155829698736959615799553,251482546378130106297258243,311907879299243541086212357,23909610725211147211014,2416152840,4026765578,6174249227,10469216524,36780085518,38390698256,40538181906,44833149204,3490025750,4026896664,7248122138,11543089436,37853958430,38390829344,41612054818,45907022116,129756600832293,129756063437094,129756062912807,402469848453416,398071264547113,398071264022826,402469311058219,402469310533932,391704363136410020340699437,33650680691584670011694,31289353326164871090479,33650536567599693697328,394124871286943072905269553,33945864629959086248242,191337842970931,200133935993140,186939257491765,472847183614262,481643276636471,468448598135096,481643813507385,472846644646202,481642737668411,226526510551356,235322603573565,222127925072190,508035851194687,516831944216896,503637265715521,508035312226626,2525699946428766109927489311044,110874169669,86178107718,26714110299565811962184,37635807919851809476938,379619974628471217820340556,257527913381994995692802382,2079954478262363281442927645007,3179184782133857213496648733010,111947714899,110337102165,111947911510,102821106007,110876397912,114094936409,4209126706414113260082641113434,3783414369405650210799482769755,25475964284228668315065503156441438,473913975381508598435877215,494455678061052546466845025,2297839181240535331792960917858,23041778044314926414897535674814820,22068380863841420033864592079065445,295012731600610359648588135,2060145022143449308805405741416,2139382855178826834701491671401,113021456746,116241895787,102822875500,116243075440,2416744296976998214624686018930,5709682305685905030576451060872606052309700979,2416735832577565334771339530612,291385511383846930658562422,461828554846805749273661816,295010370147117758516138362,278084965896596592349352316,19797493857452180284986300823703937,31288614639056880046467,102823137669,85080896402689045516132031130746425738,2416750342639168027681126224268,113023685005,102284235150,297423793991242605182685584,28042366043830084112786,229723062631056051436032403,102284431766,110337495447,83086161844304760700203810415336296858,478750269027835068952154523,484784271504135513069195677,102285480351,3819501137640591777,101211738531,295004909280271238586569126,308304126367774272855937447,2525627403204806843238224007592,113022505385,27747218134252147839403,2535609513438380717716632736172,2991152092830333721278320939438,3783299521305122794240196153775,308303240906006947791933874,470287788290532664729211316,105505984949,470277161668759962972721590,67797605706495997883648211980384342458,304674249297378478763020731,84567036350,3119739471842978618173023195583,664302963572076130396118206641637491347904,3773371812585659403319760785858,1881890119114936044387171766724,83086648552810605844948581005076337094,27009186215327559356871,461828407236833154376339914,10304702164991478401066422056653261,111948763598,25475914766627096899847914416869841,37783526058004213338579,102286004693,3773395998924588214412358717910,111950074327,3793203041324257920268678074841,102284038618,309522645737421677652578779,2139382855178826834700954407388,284130628156466261864092125,25475964356764217491936660864537055,3525797111177821447951515521504,114095002081,2535609513438380746302056534498,308303240906033340366393828,2357267556681259363553881133541,1881880445346907620353327534566,2535609513438380739706865816039,2515715418195150098764623778282,2079960525695456527984223687147,2377066133794935306396789117422,297430878405763610013012465,2535592586705838537843216519666,2535592586705838537842948084212,2357267557714277038278685790711,2535609513438380695726400180728,2436495720376259463441191571961,308303240906033336071000570,308303093296051949375623675,37634654943360616010236,2535609513438380711117683921405,309522645683349892941976062,295011697718145550341771775]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 763128877610790882725385536223419082985421974036320276550380176256213878287244836958937807682210980367999179798732535183129820174084960073547312898202620869705794125817357742652127643901537057483156608041301563621603597247389947988950888099195185996072870447780352857309691178528849892197378964765182838389098895936170180525704162637267911637039035604865286149332438767349067442404746465418397494125873918317486392489941058848885602397867602536750182569762894070560694513916418788740322275500995767114897104980269494682720661397839598371287420012722489252159233598751735240730206902386746682153228052893458318840958847048865575148421333750436039648834698161632538691737099707506795142300676644293773624732155807661363615701931770704259301076763487744854716349193956548833116633714579727193436094574013431227786632177775250641649200666158843765227865456354119271983074527108520994596151861762526268427362090437384980607771725445304198187843791237836841585083600714715003803128299597882876299248043407174348599289990163551161815997071824950067661091498929257831667715257863291669061249695649001224986326921747523028449646887998218848250456586340578259704368652689772703848462161147482597106534447180805643977140192276925553704471098819161043749635423748709367229570650061453178468878126711661645581099426303074071942542828587061642465759183886560472288289951948505602784598009297385296435553303662653707488882574133389282291605191821614629843736870861817683812062557909438780068477610373452039368500628203780052319736382014999515625834906939510092915924822646470715712403171646438596376342284182718797255044289373474901006608143937613831126638820685632729198625663153612071445451508479896463705140311695857043191374633869051609946445939987985715804488047326227281452175439777767591957394867867852795806128806421187911094698219154087909532026429168712852428244126006046554125676559441884798421486660850638457903312419605510713577385788192377889356288946202539526285867881561305007407689519583237197890902971960105844824727575735211129822552115866627173150654074872221941591815320166272015996684319159709301644447512178956333228672015578811657216624130462294570258510032797211692276309874958922177230883444054989886084850210366981215938707383097010269243258736269013626553779319262799973157456010509512165341871877367246549407067879538977130195611556227908554725620786693828155371557430637603327564031033137817591416549875163576497472788201729679077909334205619453011075694492221474211526676629655951391966632776138154826713302899645291062745569006151513826106176980870681302093324617794992845870433242630795592802212214825584197069212527374626836785023029442898641633446848253342320025477166111881816225781618060475541909797724509235881784856357590455737037038806948416755554857410532792184072307670073200676986434083763603254440094229736104290798106046318191779183033942787119184533847354288640869378667174578765739931325813942208578455644685191393747747222998045740851419176075002488483998399990560640188587818055927804746614571271543175134770268116973205972754761065078855364678189842515889942894098827316816532281623060196731655046124791561658803025553710617728037078060983578449930830596668461266164076815509343272026699572731317082563524165702844384202218163560818180345539864366878844515906075954588135014624494516608685396727613886568908311444787191847456202517988109350592343118385507967914168177663106256410923981015593718849574365677396916003479398020298072009328712968593594236308323488625593731985998164154278813783737361331953207845305029055707390635158917336167105667074512993315058455271221752290021019201068190252379533376806865142089291074631618223133697862320568956911562937125617876691053268809232043882183441131287494745561740601016004398791875750251214127197655569460084523310798036404859419581661235260138639162872667123075203059439819542186882448901503799067249104349245000754961431219194564967869106254377383525797501521900419641539836564769316041989933323587211160530753959688513626044108891311674671089333210236826831421063220516600528093609966956571281075368734510188239038352045310262188073212729405731986795335011666803133771907079805784401404692637518184944051405987407802852534643444628263890859918369380842308426882870042087980550818717697475138731398299721452829244924124910718423797406237296188311748575896594495936921602)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2495908377567178661045159596545,3763492480381408740881655828994,309522645611314291016176131,37193104116044647141896,691534197451538212190534726467527252087308,23204007592449161808782309384983056,25475914766626949163754738743677458,23041728504950476403144989771960852,29856974740725743986936144111047190,244588337076039802588686110225809773079,3793203039553154298817187156504,696982703330798953933988280747377105998364,30830530399284500837764638853992989,3109780340941191454815375233566,2357267557714295065874019062303,3773395991840173693417729036832,696981374102783336584288512231768742433313,70456386216624323759461067773664432677,23041728506159402222755218484400683,111946928684,86177124909,115170382389,2436495720376259463445487063609,461828554846790351815905851,24177890131257704209623073411109439,30992789678531565930422283925426756,3783298311641415349487571767877,30992789678531565930457468298039879,30830530399284500837729454481379912,30830520495764186554687255288386121,116242420298,479948568225676996370371148,297423793991242607867564622,479958604479581744309408336,70457359891139638563532955323616924243,110873776725,309520579431803470082249303,696982703006230821012279327862065770959448,24339961175909507221069350174233177,25475914766627096899847914417197658,696982703574227489305465605738508566008412,84567102046,3119741889989765757008772010591,308312981777792938081489504,461828407164757958756635237,1257893376615039338133994246762,24502240263406274219370601326875243,3783299521304960605267365433965,2416735828444972180940004954734,114097164912,115168154226,3119720129029576518541408604788,696981374102783355927101626065835537732217,309518217960331654812439162,195868859424670205243167355,227305210955793596409877116,27585315141253940271372237661835902,276871759909884336914338432,27747218134252143678081,250275096676392127540925062,116242879112,25475914766626949163759140548285065,30830530399284500837764638585557642,3733780710070000138483015848587,29856974740725743914825768682164877,3109858930269051490465220039311,3763492480676610742045980365456,3783299521305050712448312382097,3060299007143878265344639767187,84566512277,102283252374,3773352469772257303686535320215,3773352469772257303688145932952,3119749143249625618192473395877,379621450313938518376616614,23041728506161468258095874416710317,30506011840789780536692826153063086,85080734083956028483959120700346536624,3367345621852282965716307153585,2436488466673677724694029636274,102821302963,2080014525801965732134944946546010033033910,3763492480381408725488492253879,31289353326164871647928,1822468997229129691605206569657,3109780340941191465814249509649,25962752021863695313034906650448658,3763492480381300654490599133971,3763492480381300654491941311252,25962752096817538850997489246409507,111947453228,86177649453,3179160593728676871368181158702,11240925958081728095466312581579166960413741924,3763492480381408776077034001253,3109852885197285618142229107558,67798417171261757632956485501488141162,2476177510334501825987165655915,305885979580639835958940525,305885979562621034839184238,114094019439,113020539760,110873252722,86177190771,295005647186089369313842036,11062296758632711267518017892830436818800251770,90622335046719171352584339705642516921356880089981,253900692985116129179112319,241814238730091270764696448,109799773057,2080014525801965717620751525415156205392771,2268127411667032521142139196292,461828554846790343225611141,3793203032468739777816115024774,2416716485041508486718147040199,22068380839662903641572008584942536,1822468994867658184605565195209,29856974723799011120428926998320078,24583548243775866126092999677252584,766338392767991148349633632262495922360516906786395114,36602069506439306580971,742378168702728897568118678776271638970847843343832045,93547167085936419476263717510014937958132147459059,3343374043937576517119621676007536836270507833633031778831837539767289,493708419480415248371599808987892213555423527714891297645157291007]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 262025310937669072961896422583004292403544196482711783666937179623215760951482993183178869201494150883370393461378372364019606208860904638017415480310927754258446446467058815048960540066743057268355568735580814239038937782595451657751321046681195887701905744712813573958424959697308502570421418831234342393241161535051469615698907469123256815025769164782534557701344794918812103170433279397679236550543604990323304223526834169978726452768702503347596196654430936415791084738124472460404527867049647803236891414613121930257593240859528304004727930647550976578547278743938040204243576358422106479373240774804984431747240130162103057779062717620492004873610225865744483692047234214726010591230428993821248177627054504557939625744185907576181538991054150608774657309932432016939787531221970491857165483416277691337288160071393002801472347640201184086058515353365288886157738525595171704920563108049463929198205655720918558960041169133554642769435644588710969696218686798186311472905699367960658892780482079274960012874657653234815626261258618164214092050269516097176857392880630338891592798137788965528921846623878466765525686108983203401471360275494107610185054207207894770547122545016272099699949533291190017390331306525380607799012082870208277049559298571445687735287588576265965350757180089179279918164639162663668848866645354164211696900022456246384994151055950674234659551528624553228280308540244506572008469118080108983823088475458342313729522831519281700181678108769279156076562771120948000404466558264904190203998883642510116230165465763553746180068097358589153262207711176267174313627053890373941229542510644431002301180612426370086574555001288604755837002738188684488957837680599776496503447300344865389234147145943336947240342010978511750557781769019508098116005139312403810241527471821090398569028355238582776497419651163038502667494625006230993528755439010243972874801226974154748271808302161424620796308085390816586286905845992389689838811864514754783775057075033824323171134424504277556847659740210363630960808201413425749294801973979511290897924389954122567154491132012994332566459189396354147215759549884106340662727038654875277803069816389419499564237166070713738431019306241742628900368082600211390303816566193655840484995592871510988307766791738984616799926913303866974188891549358138349959044892103567179123592140506891229192550746274767188720721193187896179602220922906563136354251461897910764118443403027829272098993041578200137974235076613347624608715487266561693774483057050079680765140287941089472366985153499116554640309627689401819373647862919857753478181674140257861116974099180780668891366871807106337669511448510204718303545472294572004927776510378668184003586070477904594856590863835617694684395395137153534989911153270496068191537734980325523233938571586520691557242878539746906281356103332531025776881426631833763674090878852942371319281071407468521569490132211399490604138712288887589251015078667010347558050630454095047937165675119749249892583787445431417466671811198618404969584875735368368069125358557085882202608657121502927345156308754515801257469263263545472061989080328624180958141450888855511264031448161952415275026460161260892705960718698663051720422606944176351667212696727466846902495037525711995042728001368744188678196814917982096699442337728699279303696391181445954960013145453244719708152663486)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3109852876785534289526578058298,305885979562621037255627836,295005647150034184015811651,23041728506159402222755220095013966,67797605706496000835523644320311874643,28272896474683411898701809358351461865091823397744500077461016712741557334,305893801864919384413312088,34831632655246777521242,231611567893644918303349039722569628600789087175348815582813554776708649751646,111949288544,18824344290380910050531342291866723,70456386216624325530816945786311742571,32470161148251430589549,696973397761173752458366480077895551161456,379620269776376397172642932,37192743713720954688635,3783299521304906568672933287036,26043881735241000870702729293337731,85080896283817780883480220993607144580,304674690433802035743036550,696981374102783361978372380764608531010696,116241962121,2436495720376259463439580763274,23909826915584906826892,302267467254038449236808846,295011108088938300936131727,29856974733472189105270564448539792,33649779844097590301842,35420667275173707650196,36601258895891119215766,20284846164662158320711406885868697,23909718829193849738395,696982702356688631741398027796765650130077,34684040540910610683039,33059484033738884519073,23041728536384761322409794609124519,4540129834176255145,696982703574187872805471228387572096930989,23909772878986988360878,32321614270791040505008,3783299521305050712447506158769,696981373615698460698393135481845781009587,3763492480381300700669818606772,275657520292891222070826165,25962752021863695313034906650055862,24339961183164980600127593654916279,696970071039894946381681397786508253992120,2436488466673677744489534002361,37191554706249824998587,34240472037204135482557,102822352063,3793203037191682791817545258176,3773395996563116707419159270593,3763492480676610709047746139330,221258367996216803391902915,32026394321216353146053,25962752021863695313034906650318022,37486702611429177889992,470287197922664710911759562,459410703171527897864082636,33060384698677232178382,252571493743627527547370546258772759760,421300193038743829193928107855562759592489943374397351979612280018,421300193038746824176158408208367888493633387217375381899375973587,421300193038794720508709275037824526972642783640064920866071155924,421298987639009296429561974341935277032912500711062449095214798037,421300193038794720508530640405156239643031207984651265605752493270,421300193038791725526300340052351110741887764141673235685988799703,421298987639099102052759909710913435394696296986229290951861245144,51428270740487205898226760438310840579510562006070243453998297,51428099047097775171600239177707981671759030135780100182807770,421300193038746824176336955728750244112529216004320506543919240411,421298987246690437967894426602198438082433349704665233816212640988,421298987393833958421689241736747713456660869816386658067454792925,3451289535869175406542271013825885316611517470726938210030997199394018,51428099080029426814589007466719509049146967981086436358001893,3763492480381408751883483223271,188758245818256041771140290495912908009,32174472690159777060074,30108185147923100734699,32174472685761461818604,27451601799733551109357,34535655966782998516974,34535655966783267247343,34535655962384952005872,31583672463447323907313,29517529023204852634866,25385530408289024742643,30107896891158669956340,31436639013189729228021,285340291935891636538873079,442485446296811935570007288,442483380261475680100226297,336094070185619924984599802,336094070185633119124133115,319167042423477278177629436,442485446314837330271343869,355439244482730615270085886,423142632912737698656752895,285340291935918021595534592,406213243949297436000261377,379621450313938522672108802,295005647186089374683272451,308303240906033340366492932,279289906697023172663088389,297423793973223807016080647,1257898213499540007081870234888,3763491271455481050856539723017,3783298311641415378067088446730,3723878398533908730530352502027,3109856503562975099229216085260,84415795567524424396280674722102875405,454574852247050402700891407,493256788495342665231176976,493257378863210619048629521,4278468278593876283036271449362,4209114615680069486109910996244,4209143638755366494641562391830,115168220439,4248709354123799555275068380441,113023030554,4169524721794883800937960510748,116242486557,104430277918,104430540063,475112864947218479671547169,475123491568991181428036899,106578023716,106578548005,484794898125908214825686311,489619974782594029768021289,109799249194,109798790443,109798987052,109800363309,51428099059071858264658288374795756638492382150012430759925038,51428099059071858264658288374795756638491201558391713348621615,51428099059071858264658288374795756638489135523055457878840624,51428099059071858264658288374795756646955010461267424659281201,51428099059071858264658288374795756638479100386188563262575922,51428099059071858264658288374795756638490316114676175290144051,51428099059071858264658288374795756638490611262581354642969908,51428099059071858264658288374795776461249193945039598093505845,51428099059071858264658288374795756638479100386188563262444854,51428099059071858264658288374795756638481166529615615352542519,421298987491916662904080698366326838402337844127287531813091579192,421300193038776753902367883532533439741568239153953386649179034939,421298987491916662904080698366327730937299128257899649689176675645,51428099059071858264658288374795756638487217061671792085472574,421298987491916662904080698366327081900191811404446083374988039487,421298987491916662904080698366326838382525967795442988897738167616,30255578934535570724161,34682797512225863112002,4863988760683451717,4863953572553266504,4863988756925355339,6277844106613161506980274187545726365397413083947243312462,6277844106613161506976950225110419967303253452669003404625,6277844106613161506980274187525904817659011623998760850772,423138205676125801732085077,2416677798529620899475105158487,421298987393783065646209476378951153228001451086150857529198810456,35420883269812655396186,3842686782198348028180892357979,897986070980790432665326748704344868022670013302510943,1822460533715320677875036231008,421298986363904156181974271137375100458030692206486861057832686948,305893801810869576514278758,291385954105665107338073447,98525484395,2416750342639167902335458448749,285340734711818994744169838,421298986952388431281709741537084061046135494881464319920997045616,308303093296032159240263028,302264663006639271734515063,3451289535869101867720455115298549337482161411969075134298834013689208,28272896435180655283269666981026295918007798897322543402558000555879208313,2436534410725430145565474788730,2525695107773648276458404779391,308312981777792936201655681,3763492480381300689674971223426,231611567758785936558174187762351386209893495848535308299803188332701835335043,25680461966938727683461,183777976401605026627982726,2436538038388332704989446870407,167502525477800362327216208234809529738,295011698492852656843920780,302267467019820483630142862,32174472685761461917071,1377629194593401295419422526826369738511763,99064255892,279812878904908069674180437794372588952,85080896313483610685307660605618066842,2416739461273719753907621893533,27156778182317086840223,1897361963742825176970447396332289164454677690696316420822650098747425944058631584,3451281305935908174343459358770475456072800560325810740740816607548834,2129510768264001333967905723814,421298986363904156181885068156580977965464549333396267611271894439,51428270749467037511803122281728816245213182556825509352609193,28272990837788961391251234718652810477412546617248478161194511363587610026,3724005336778040008708385936811,2436525944407211570107343934892,291386249379750242970801581,291386249379627078609573294,2416739461273719729718365951407,2238410805652363463629657445808,3179141250915274771736566568369,231611788803459428472027120034734841268933367731490238429107506378207719757235,2436488466673677744489534297524,34978377824552296486325,85080896313483610685307660605617280440,85080896313483610685307660606423373241,411048357058066173695497659,504135645168392620147873212,2198811229143595156785464645054,23041778053986332737620788963055039,25962752021863695313034906113447360,2535592586705838537851002164673,84415389364680805606876328701983331781,299834856075427733699990982,30845766654107052021191,3763492480676610673863373526472,443691420259010822885676489,2387020430027524740010880538058,10304702164988674459872449950356939,10304702164988673919436088834692556,3842681951956134581177951196621,10385851615280202687426567234557392,307092543226093552830649809,3763492480381300674281539540436,29856974723800044570495395517994453,309520579431733082278368726,279289906678997778231399896,680636517184281176642360187802761217316314,3451281296293102847444925481613373177329512845844158750348332824958429,51428098921375019065215079898631405411669945947937332630820320,36601637270827585770978,549962108708018707482251286044621739857379,3921925832277013384419533460965,82955900390,36306615475246240863720,37783490024808610928106,10304672454428764718536550725424619,285334240448990937893737965,27451601799733551273454,309522350535433726526887407,3723985993964926174641591162352,3109852882245806566348700849649,28272963877841691442640510523145266690870828031628311274007890398616131061,84415876746691321939933853713387918839,28272963877840084455568369769577570679822575086275955007400339368523503097,3109858921414632362678089487866,2337514919485481402737951380987,365107256982870868519884285,4040787420632753455921579234815]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 16702539683397809173335454789208118393869817433139713409361868611240970511773996525079074354408187557568925075735050529412571174566122511818776498746422476214059135219147518836046672159543699141493409055625182784536881941951654858661464465716016750881523463039801547420748280377061201117212671558372588645885800863243667792371220897014352182464200251402133093050524370307620402352898012019698592803740619354961314515153306987007499863704704454297739132936015482048529908794429561073978363307571193251959820158648478806597404753088400321022707891885052306014328552902606071063622965977794042290227380100463294511257426013249269218236835146583871221786036027410358602608214068441508399018241014599284719374088839978583597106677240424324514837959734454941570410212845436174570025935040411279604394297780430027038996607481809631848485212160133020032461000917134112253448344018381365092483197060404189301560121580266033043623902794048807253781713704012898567065382495473165998293173688670619812748376891045585676982450114673674610057851917069989750930479789823752384886017305062597954248479443575858174304162273785542531118825492045106522058982124780355492646760896931573935892427194207193053428101571772961048395934869261618146199746833905607812406020662174860950196203802390805678731438713708413358990644316040784940160540084521579867748291612866519889468932999385244533427937495478790544922727834029795886804622737410040972630177870700135468320028318687711860604520768995339376700508090162685767079074650806827887250363864246756143575082889428121904688606583516725822171721300035047311827808508391803018243446757333107426220893950551743830800136266638448990184458124589347841899365651742705564603494044894969074235645756488797038620487490697652056611119861889956652828767776050149807679704714980494559963435299024770138990049785562119437419885792878411847266836503707354286516607711201679930449374657396508812399284834013802867451511787044336855491148680959389447604025466581617240154384876324789403686867357026746782750221630756012976852747902240675533006887049340257107195491985714293129595636594224671990514130257005916428058664001311885488855130840718644785998048395622908150648219348852654488055015546214235726461870841645353077146661165864047756335161089603946797858393217470385403460363740693874719445620857231199214320663845195861766553500087279253991609491118974427464580842594272432627519475724950741687697799850788535791293948757435283952097266581977660736228091837801533046250616932500897865871020365487192947529641386506865498191698017171475407715455119461284567044187013773840114469916391191595481298934834718841671558318931585651122094552243933503240184476804193267773752915643489125624421257014113480022367923846893037680163497953809840287545163606125528048050622636135135593245792167742801795186541700477331250332433746398238297397023502871808875083162703841715826669662729672953852073016324248600600634462801847629667161385957593444034765452481988183219617595923763592985598747736147145438966957288523553739998549017431783796906869757765664295347858882742903730187530648511056421518325077256002751202366743928461540169692678827587326528924535929718120900488364398848031972800206207933054627457035550079673391666788107170227066934243152562650724081450032191511214178765237524446673904235932458361172381942709918335555344455536197555154510010632561170846264623174370972579250039132084104146518346154533380693821769639447647299237272432379341419881782804636850259264400453623357422808699539704851261806839702747541854896312445124450923429798160592563232795779678968978607585288278494418701521918330315428910734768066551666433078912615053333411489622721431723823786286036621632106823877953804835367751611510392915414689160739252143802051553653970959050050749334759973584433107990867386164487413308606663221585656226918703710824536594036751402660808316334460503488)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [309522645611320897482626561,51428099056082722486922163151952133065090670704023981641340419,2436553755900015493231129433604,1822468997229237788991648175622,3451281304730483958801465524777481435059546196915670929301970462086663,2297837972314715717163786212873,159526183382859106899611762777817355787,3451281306940342585600393810530869132195300597593954016517679712474636,2535609509748491449034037270029,421298987663601054965263287192843864423564359911755155613902870030,309522645467177120492656144,309522645611320900167079441,37045314008291889780243,30506011840789780536692826153129492,2297896001934901052658784933397,272041074704264614342399512,29856974723800044570495395249559065,309520579431865042733405722,25475914766627096899847911732516379,2387020430027524740010343667228,28272896458225955305296422712317654148473794540751940752638283959902311974,309522645467177110828193320,3451281308145497057975741486106080458637309965175825734438311366137386,6277844128170935105707216946071703747004104846827661989422,34831632655242214118960,304670559425987825976120881,2436495720228595419067758450226,168831266131175541692867213699493434937,231611567704880852764888802025667671953282019564291011718504382858706153281085,3451281307944556242658136979036117119431366609077947769789204430493249,297428959638095568348845637,2357267556533577324573147829830,3451292826878535302132670705549958351794569230093250043812452068398663,2535592586705766480249178592840,23041728512206245164304390127392330,2535609511666376301565629470286,309522645683378491520423503,3109856503562993133419739551312,193451598171349688572155473,3549179592655148627,35568511494295473493588,35420883505112438838872,25385314167316786222682,2535609509748473419229479867995,168822178809387606603971444087015478877,231611567785791965790409003421907047240991115358792176200149001001712099432030,337305357765055501694080607,37192905966481298560609,421298987246708398727069401362474217701396094031945727377264252514,309518217960358055976408675,231611567704900598819576656498173531605252773338673458828177361490656938071654,259947093583189105867265640,2297859734160186512993977931369,309518217906306064357267051,28272977357811208049685765763314140878180897605400919804394787937387976302,696981373615817302942164531988236096935538,304684728399169200084915829,3109856503120091105275994412662,2693894148418124077380078540409,309518217960358043091506810,28272896451640923454174409549118304967126834787294492611795221022749136509,34481304692310739782954165007095423,307098446706524521676904065,229723062631075845329589890,36602375944750834128516,421298986363904156182241880079757467935729120825758641397515064965,2436487257009826217531498337928,3892234614885201898028365321866,461828407020607583086941835,23041728512206245164304391738005132,168167626293139806569753700024512583309,85080734083981415483268999769270228623,3423140386208716433,37193104124854432077460,304682366206947704148235926,304682365954746121257391768,32617194547928806299289,188758245887610907264672341348112570012,3763488853161210035830299432606,10304672454430092956116870290118303,421298987393857905126016908581062480832644926113663720522171455143,73112570400034631188710815706995168937,17525824341162468728607610947966636,261155133526676654541412014,222466703393909317098968752,23203690676168195185877944975693490,74445774203715787254945616538280203955,493260478438632557954406069,696982703330798934589699265315005591983798,32617663014660034664119,2535592586410672580881959851704,421300393979633971296691177731922462700621237427931793486202705593,3763492480676610709049088317114,3763492480381408725489834432187,3451289535869150934517621791027812912460852131501241672905023692904124,24339485792427016597706669793253054,309520579431796873013663424,2832676409492885720764097435329,421298987639099102052893714182104619133545511295865181120897128131,35273525729731649312452,11330020030572722020701683817109031339832252107,295009779797257610433042125,33059303711606328694479,2297859734160186512994514540240,28272896476328915229891874273622796827548906045086200838209410443410052818,577178715886279451109385750502753301632724,83086161844304760256977487909752542937,3763491271455481086042254513884,3109856504005751019983640270557,631635859755516942799583184777927449515745,696981374102783336583550101968689448752866,2386957564851436698406093625062,305893801954896804196718312,32617194543530491057897,25962752060549764298615998326019819,4080405121582948001592711845612,51428098921375019065215073251923519035123183694550615404222190,421298986363904156181751225569776933964516692639613371673612293872,295005647150023188899534579,2535609513438380717724418381560,308303093242002159461766905,2535609512847994848568916416251,2535592584787124932802786137852,262368634679266714182948605,36306507388855183972095,23041778062448813709110373809428224,23041728506159402168703226862933762,2436557382677474330519436203779,28558890586300848794977315641628420,28272896454932736528291402463644495311507316465032360430143624551632639753,24339961183164980600127596876306186,3451289535869101867720454401663811954675368259365531849112347892160268,302264220284781517201020685,244588336937372382973137612716209870606,2228552017806835285576793921296,188755243625473333767035448267299755793,3525934928721257509079556953874,229719520423821944275048211,2228552017807249618943145875220,37488107906035924113177,25680714304861597832987,362686601186334227162306333,2436525943521749829172438275870,302267762492004611255801631,615300976753017211059428764651775691265825,421300193038791725526434144523542294480736978451309125855024682786,25533338594227804313380,36602754042585672193830,2228552016921805903403476588328,164841797301674357781497504141376493356,28272990841080171275063476790326411075350073065499699147427329882490574638,51428099026137283529180986455511698871358270282231752529188655,231611567704900598819576653499902476584221400463028539517071918025690605066033,295005647204103770776639282,30994037658708343454258576972453685,3451281302319169562254008909328264197345903118099615045155458791675703,3486308759976618446887509301048,270826097397764715659138874,257528356446190115056555835,34805427028982903952681496392341308,67797524626382444011397843746247808830,3367337155682124784364033808192,3451291181373830864343841649001402586910112293047552407601589701744450,421299992171542180558813414798854984037470703124980453120062428996,28272896471391398227087406262231078906151985821895413741403264408253011781,2436545286334863663240038782790,34978125583382422361927,3451281306940367039674514637440782822867668644346930510461353224738632,19959713518990767974763075358463817,231611567853198413471810733309161970225336133082222744243470474700076398581582,24501794604991983818438259325310800,307088411101201899805120337,28272896471389992082702969242824079414732415027944601210655099716700641106,478752777568851908727478100,307104349142302925967628117,270830671523630291931273047,33060384707474399074136,1260165177169609706096111527340017896493736958324053850,223678285760878498477250395,421299992245122906549122292241400269944931891007795465664078976860,3763492480380742148762907875165,36601078573765005842271,2268149173217337386396398688097,243021246520722781740603235,116934137487897352642136990897105607547166095480681,295004909280271204491106155,30506011840789780536712614140745580,1822468997524277513199124158372,1822468997524277513190264510374,253908023169185270478725872963636598697,6277856101159507720082289175725978589879072816311814756296,23123185018779166221138430469642192,1017715208382050300251315152331098527013199878228744149,33797822254624552359895,276871759909884328860096472,37634654943364911503321,36602663981589582616539,362693684952237913229596639,20121962889880486367384436092016609,3451281306738249183966598167002316704947184382337519716461745668003820,15416473566350498960768513977292783,5709682301696517132684382637595283649372755957,37192960029470452226039,32174977212080062175224,15543226267688552255761399605167640144433280699306833686531842538141807421348404697087]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 267423412377540885612829689127247498949170090400745684933865735752621218410893182460438247868265475791643030596795181869611998828959725622921863120824843924038755692976444850329137737700215620967692366816502913852670095019614557630777979318340351919645515604347677288101332038960226909497385302371257711730323245092188546302559700038778783555444695401238789273031380468095811855982370633790248718110229553477925873926620689736784617836482262578749350613965630060400478349287651167923493534482590136664139634447915580593795924533629998330191428723390640153346352705552066166464347543614432721570533476677706926117241771170676822742484543317849365043509502596350593483397744861426264236710553076728559918555422084233834945888382759678588232324768519844153359222240538811828307318248637172589019813692805146890834832531770787420190881984917337234172300186127105522416352549125356755583615714405543246698489411332449122688202954520238534303664791014725235114356138980653995408940993137655927663489955451938591715160908884851121368181303394635677120186208267893010714265120673369433301440056192934822659752482835892459479737654092868616012045677153550617873853197710254070331216531953479435224448920718885806393688089080707103967699832376757301170762993450270678983784842465544497163461051101283221804780020746312280614250438521438535183566576089556653286890513876173054853526936537832827897943843694390610608928588404490080545352699713642280066409362647170796143986139864595728111076977877868330873777575456831552702705430737911611408567511928616017857445577178861411138745864082077622867243039469507027951830673508486531669731242001282893503597382337182483792529523160085676216832558837445039847986675705366416635156457290879433443018565143688789008474971133289844796620427349576272028938829229242436907441134341486749914217255184423670382010489002458670474995371275864357413281843244042187202552013674604128993878817142744411470635900318136038416385874417385877323232887562976409382959422000675158781031810921645853865027512049003705952216173191966961158745044299725156209678557288056757635816212792481055297755400247666943519263353815390963508036747921251310098873752612114282499108804443167550205809175102312277149964442335926362739567925390211292596294355152098765795603590274604334384119954626103688518076509895054175778714664705621393618165578278718910621541405986050680877786706321559142434585109175236145574143062076720122695480603601431073251584276097213470454955020162101640038934467423108883069987326075628751591133310164547196900652986112442547739239411267449178797970711960372669419271101508659784541153501969235123241872974638126639091900304968694175254037559521938605061034861394872201402970710850810934769672258942636580910203903634645959382640436812800299238351202501893692963129597108110148517498611377001647789908265366467024523549231902032265692358086434720558640770803118720812290995174251904584349874918347030180916770460709450298817670009646879213470884645114319045452766271217587795761761641697221588494122532881101033389294996019812229355530593881956009756215713429196271651652916292432439209142732577771882705146203788743883273783006351549906312109304745067910998080672797455070659905361635726770577252076956242670323410412898065763438115292019278973631255992227676189787008816536572573255904773217403016997642554362904127200995125211952057349096875306110635637489060153389405708746813938702840674872449028523534171018093923785969637743213022198286121600616847624355856413659640920153602681647537746118462108174061279073842635383114827807146985314013814934349517788690856808583176528861405755268636161376198178817146232182)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [28272963877841088571151695919567793053043368878357782653895506953281378306,36602375751210209679364,304685909206868138118912005,37488324131594596030478,421300193038776753902367883532533439741568239596675244418208274449,307093723817705459116808211,307089591747032948176328724,307104349916928658944432149,6277844106613161506983597257515352588720559373314159450134,51428098921375019065209628734296172938568479641848662887143450,3927605124642084891,29518339688731844581406,51652612997558112589855,35421856282648058959904,421298986363904156182286481570154529251357389005231872205145413667,298631686324555234859128870,421298986363904156181751225569776203748253359608062898576601028647,3451281307944752429040748212547828640592957969484371333741865614612520,459410703171512495842433065,295004614078322860752017450,421298987810729621334929380628182919519726743922399811053305108523,297430878387744801109088300,291385954105702490733385775,2535609513881102575493447620656,272040041236183747312162865,309522645521233511772428338,459410555597559907776632883,459410703171527889005484086,259946208121428378947196985,279289021235282238562310202,291384329711228145885452349,305891440501511969968035902,2951402603913293970901254084671,2268178192159897108293098444864,3451281305935785559728567225624713641171117497648168558374902054164545,4209143639198070324804252407874,2971186667866548685143282325571,2812711000024906160495431030852,3367348035571725408464978876485,421298986658155274477050287481162106007897698819436844302252021832,3783298311641415384663353432137,3723878398533908750318340184138,2812711000024906160493820418123,2990941722028486155076035450956,421298987638946433589628015424479014816335124478682272367599589453,10304672454429650288379272804374606,29856964834787577992600495460948047,10304553583165017636569135665092688,8600633083084024112648552952436817,10304612958345950833597208045688914,20528274684314353165447461222389843,23041778053986333224013949181925460,23041778062452503310179474363816021,20608176124192823071773857920718934,3451281305131948663839649603163855586807474949620908499644091984681047,19878900793226070776454078152874077,9087618921352024811390322480584798,304685907207250112625547359,85080896363065285472934564519535351904,85080896432395979681468187071650699361,85080734083947566003203784101304637538,85080734083962073113039159651401111651,70456386216586847059251190246918002788,83085512351595613066579389929799948389,15543189206981223849741904869886821384243856133522599221380977791937086535988681807978,14274186705065594804948363146619334659224279147,109617440305272269612466644128948348147298585483372,128617809089700860333219428829049656055407378110577,124232813523199499542396869181042300533244967458930,60664682252001687756168255950697324383790985523155014730848380,307103759765233473282513021,20608740705845667904280375639939199,285334240503053958722787456,2436534410725430145565474986113,2139417916241367092773257386115,2228535090779325331316591237253,2228535088418015971499210840199,2535607095586705494857716996232,308312981777799533271423140,1881890118967272017599482239237,26566410085638273341705,37488107697126567352589,37488324114002409986322,37191734672094975072531,2080014525801965732132583763304575209904404,37488252056408372058389,461847149182795861154797847,193451598099274489729489176,17038640560222510199717403774598069585535932697,307092543171918399801235738,3783299521305050677263940294939,309522350535468904187861276,421300193038794720508843079509015710711491997949700811035107039517,2505874764828293120124231489824,212796772756690750714386721,421298987271147503781814656747380008576705663307805005033660750114,305894244640800547561445668,19797890041790804217986280237177127,28272896461508728200408964386524284898584892221671376613431607381682198824,299839283726515924628969770,10750255137812722857451397988197029035664218412,299849023607386843272223022,379621450422038109479049522,35420883269812654479667,35420883443539787684150,1350389322679107626046644106750268573063486,2436487257009934310518014187840,1822460533715320677875035838785,3451281305935908174343459358770475456316229095695517016070126268488003,296213834703536110908840261,51428246220555628505501589103630024052162466115864319245588808,1822466577016127052733388953929,3451281302118302306722001124791949112023001559581563908068498402613580,2525695107773648283055474547021,37340209683300512241999,1842265156787323341012868405584,10304583255039596334192866829474130,36601583168240442186069,2535609513438380704520614156630,23041778062448813961316353404705111,309522350535486500937537881,26566410217580742482267,14604850333388930756313263725517149,3724005349912247896576760617310,10304702164988674333771660383983967,2436525943521749829174854392160,2387025266911683102404143880545,276871169560024181851691362,10304424795087642664599623622662504,24502408684908899866776931010025834,305885979580635433348995435,309522645737434879845341548,4107678716832422254,33059411971728812841331,37488252021223999969656,3451281296293102847442733229157378152991618329900795515152183000471930,22433835009961551174012,37486918810581583501695,270825949751560991858006401,290175847388020042164214147,308312981777786339131890052,2307781386147956292213910673798,2832519253416520878227651762568,2971186667866800910915966474635,28272896458217719085766552302125143552675257303886774031941437010633202062,25962752021863695313034906113186191,2535592584787088904016773519760,478753220615010640693238161,85080896432393562271902303833058974100,297422760703314519340652950,37549733305516216919355087254947757763032488670834185838087652401700084131,3793203037191682791815397775780,279289021235262444668557734,309522350085040771729627560,12667846962434668445791533292239221499156076978,276871759909884336914471350,51428098921375019065155178902560571735722442642202073871260087,2535607095586705494845100038598,94229993927,1393966071762472687780312526587237726493147,11062476427722445523026713125285384335242140155,380830377106427428381628924,30830500685095895032000235791358461,309522350427382525747665406,8386082106245305951739894458731528274644933119]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 3186604026822732912131435632800444244636224593610471150889825333837766377523179494111857645300856313177577421538514956209241121475628886545546001952292923175306801309310363040987488221460488225247552999528794963513920310879854339025570766108029998688425067677171688837340042390448703289636590743532527647057216845438062241936905521152422048458240066363605773546987810103178008990783204994620233271195465895538725951160539674959755787353624517089999519996836565059990081166714935632038663030277855987867590566266673885858482501849274137315352812818468870510571773975262266390361602390839242415387877556427343343770885412637658785952984089392964613064389295360209532037487751677808218302258819180810970007686865697379460886840750984521596071651363005923952830341571716405857077968376486041893627385556658059110918925881957507053931540571515453444535740202322734191653457512514804318015183886358056435953786236083999771075891134120930652447000907228468845905058805669777938853921814685862683737927872923673319264454054813687287122341631541233834415540109110933016842277506609469669903337734351091877853639119584470676282743568051648296238035813045287295838164460288950729395995487904011514900833562962700245454500295941466729037999916515097626320270778675326739347366735898421165668823555980964662548204593534502422848929914210781813823179992459759726423614007672427019369872964075239665205049491830703966060942368537541748708750206358735288958959979988420104191155611292099988874942728722140680763022838258485063360549811353899749316995275223872257350550431356139002404151687965545724113166795204987693696424069312089632630800371437353970075405321873247095515003700682658229392130176947571939478290854024020884514926318125968880824034551195445516883688539535936458429259826494149287378717591286947815058844012570006717493321512504881674809728378196051920348083909426390110948044022075191707190741303396431141853320297170088700429565097714544404272567360639728333754601472381894249811940313840744557547340821067389758474424356015567879485417117836734995422862996033844990477052821188492636794592595424462172970925592649110755693818165631313680724718516047991089938019299701987396528036937258713611009318882397545387438045430208218362854242832653791742478236847932813294932952982513831278908148333148097356635391048687848220915791663883107052890519600761360159633960194610776461594449353820890597187354607866165699532401979505508964482455444665548192333616164796124770451614018375771111290956045312154089703070998939462030877014238611426043098321654358277708879819103014859666327350126688411242106547812680981946381641710831100329839222053793436694511209404903229422464982885430354435233677883877918841148140232151632862580401775020148244910657632653355352768971119711401792759803014353543639269533012910229901300358957240650111224347324955877125765129884464529418127805411794483276850176823293072062996848974042491350807239561964962696697318849813713273171715595684509712920134009903842231555222611349314006159042160121737024278647680458630453829773497829501589421013076955361518284219545251531911315451206554161076512538369495176574484704371520000769127156916827338882964051394253316836679274235172751376592967032287678565712551024419628481523795901966792946042103896207403257834083127534626547236265216904801276749440367287015560222532696150976146902232744324450854221998214859155255424205526935959845566746665610264672365624916161824526582527676472984324892411835779031508823829918277873315068480945298349776)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3763492480380958365525756189244,3763488853161210035821708483133,309522350535444721643166270,309522350535468915193944639,459410260377623521054333505,276871169560024183193868866,162184639830051325739460424228714715724,3451289535869273543137799494032220029478477671888077973127174493739721,28558900518836120726630940724337355,3451289535869101855744909985374393442914374740088308786051636635015885,494463352555136346871110350,788460149547495920731660801376610351141356242062821473760148007171731237897677536129769291026204406717139,307093872184388361979370197,275668145617477685215926998,29856974723799454220641849069542104,3644650234838854613822638234331,309522645737417289002293980,257527470516030837902383838,3109815400085126236027799640800,1043085767460444799678305037589012884737793208872284041420267761017636352231099041696818141942,3050387024349236269293706844920,29856974723799454220597860818655994,3525789855851890215112350800637,231611567138677543126924493489050405448472137487241234541390832238095780485888,170161873954815077881240089368903424771,34683914569881133914884,673062792043294646260447550840865472115719108570864215663912884999,217629965278106289374599944,3783299521305122741461758974730,17039772999334722879350224727990971728993458955,19148912316906225125729595191335694,10304583293725074879822016734468879,295010370147117773816503057,4209143639198070324807473797906,2535592586705838537842411215635,191031531319292801675959061,270822702007711306288634646,231611567462200194744791897964703106851509725331524838295682864385837871799065,421299992171521222625111082199022636965554190459255383511073200922,23204007592449162097017086804531995,3109849250008075445639591140124,2080014525801965701904715870424972638722847,1257893375287558382342231792417,3783299521305104727055732284199,1257864358263297914518566247208,421299992171521224086969531453102045139503594667900776951101430570,28272990846016684971553009880147796603357834277204103592355333476614839090,28272977357814422416232719928014733260566819595584446751614201851431263027,2822606057120726298712267987769,8029215713295252503451276626264583061159975739,2436495720228649482054496197436,231611567138677543126924493487588725367064032652434508663606573436127968107325,646734719126155349585968043919946241383803499455464533868337568574,640152700896870525417348167189716839363872555992930214414943132479,659898755584724997923207797380405045423665386380533172775126440768,666480773814009822091827674110634447443596329843067492228520876865,651671232798118967712432951467621619520961229310055633481641139010,659898755584724997923207797380408372045874908638223532798384184131,640152700896870525417348167189720165986082078250620574438200875844,646734719126155349585968043919949568006013021713154893891595311941,673062792043294646260447550840863849463527273305601811681915312966,653316737355440173754587920650175643403734442917998853321732004679,5338490739082190583500250738422758301850252935104081639581526591970120,5500250419085094422268252828944886720689785923336588267925891439303497,209388625717680112727797485380383938782667031399297845481210414310532538309698057440271179,646734719126155349585968043919951109627617358451077913686754368332,82577259819165736108860923748557933508059533567561281367993473129127211811515325789621784290944817997,231611567138677543126924493489050405410359182271614895613814845256796509182798,28272896379233098526235900084380321612563190589358805271802070183996988239,175073322405404834419076110258253276271860929473986186168461669114882685018718707315317584,231611567138677543126924493489050940693584808650223079409078133509757853702993,79549711034926631800834100520950073072017775192527729121467218,231611567138677543126924493487588680792800213196817549862237108513848158198611,169105443568487394713211523280491156450486713847512769097406134777958218091094619984173908,761599071410886722474060931533272547364924454679570425140358076438390885046158886932934569820950643284821,2505875979804860972505930308439,426764392713056352966679384,1897361958000046433295765450725164856958858219700297502095503581458132498726984538,1897361958000046433295765450662300921255477781395994433748416349967020382486666075,20528215261982803525615111791057756,56377825827973983312733,3451289535869150934517621791027812912460852121828506950414683207539551,28272896454926709971124137659696647225575489812111064120095883601952381792,3486291835015143842081210899297,3367337155829698736953710189411,37634654943360616012644,227304768017763045266856805,2337458097758224101335254604647,308303093241988962637880168,117296033371223016865958704832009554993493043911534,2476177510334664025948669975407,28272896379233098550797740223230855198584475524791406750411983313261468528,28272896458217719085769548015106257123091391459275128948025096141221567347,2337514919485463383940321647476,14848506667860637198618251117599608,309522645737434884140309436,15543241093599876383283715604927100417270322332567825142163841310515692775848840961023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 147092349289180469595127695576613604040548514189752281294036294083282576070647859053002380858595701240837256818661880207765669640330247722476765728300630469912742511730030049809453870852535445946118404085104333827792702528064237152453096936052434124399142946033747479990167575784425128221887055237230698628148737771509353868081517133291310891252527670338856529534190407244310713832520833112312865566834835944651182869379500192402870708112740498879897408415878336481829408074216057178718577953125742063145617538509575068586666062563199732370889529900690766422013507701897025831197994392431818194838050498968798246205664183585292916160923615772418071006423371621398972521493630271564416309582826154781906006005553093719598817072738362806787311494289900974509231839347557456892515077280829748758563956448401571015900425222562293214129348267027604026692017105410864562207509979099183333504931074228070570549160594820700986310208874422106008960824985545179173297949261303963702977434966385872579834134411553843966409504174869443015186358687324133552806606244915879984942628207633734500552258822607140615136052783991852205587194897583933607742302341471845001493667778741672642976807397472860682357297555608156141641590954129430663602688706013175402672531188056107365606966097582683771190116959781154552624447889527612602148825208574413166952880766979552593664079993931919341242686238281185626369623659591923274619700776398245025237842616716693729458935624539598688072517000150070297086628524226718793423249499620937101021335465580983842396450177950472385965405930463798795749653199619462541562038592919726080390574634049622993050292209699389439758255207334201276296036659238488857178599904962294262497436724898805564742840668075115020745844518880429927864083871086150744239270529298790973933405310284086446063537400834882679764164904795947286818426437844532302321450236434449061966521505121098276279644738309755189585756717412786687161319207693154496163095261956041018766191397289989120589864262814343556398783610166961282135124687978410359077416269130008694826580507044652307238796283142028941041390925875533838885871394815665481791997704967983517568814419797091589394960351404876696623518344034741998349129224924349859025471576957269923264204113433035446272154971932286423478345247499618685500850617705919600763372037429575748483286161025433755754922792960759568105419167401299583861432505747509257991826129853106397623095270562002247306110840063156428798757097704777584806827421627525110775237743702857903825252412543429935416866588316965123468204354938139098750780296481130897175277239950400580030500845155108231153423378847383155790354908822049293755984888664995822520054689907944128815199472884861004172441162730251848750234476615426536730757447722746588422122877151615357107400829053077700767070646370359996030084784355656002051626023371839825339125252517144574657181623915868559774270604056953839263754772187401374636122519493759289995646912530007477150177158393475689596900750544075971118877091783272484089509919390345534455269554996118651582073909341499913909757018871367312162583396230359340105763827505265986155570282857668359641575260888766081503864194472179549344)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [285334240449001960394366024,577623527718664695815459338252540846796738115356544539630953733193,421300394028673840296591136699231877611256622090302078612732288145,1897361958000046433295765450650332319150398877491486916185946378203429646662507666,291385954159664306829434003,11419293827322497452717659432482458985823083676,103082735364006472899853132127785836035820886235034876549004848484212364443746258243150015817568165032,231612230515215748433729341929151081331664149569942434241736461222900757601457,5709682301696517112872505862614483629014391987,231611567704900598819576656498173531605252773338693280375915762950605420534964,421299992171527210396204178757322240621881811911897408010783202494,2416686261453242200233012403397,231612120087265969850534273408206883215113408360238394560094248806225508474233,19878583880573357099700322149080447,11348474214097295257523231119063332973997459411280021769280169623592976000171597338844270862474624,103082735364006472899853132127785836035820886235034878375881895147841012178545258509937705988560985495,70000468027294982573392616387468586276773231215326211100457172168467837597053021055352264088286567935]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 110776648513309055150061157755983837303557310450258201840364073246396565064937122451297970998557992657748564384072275991142601791213978211963626338354336134700399433407988405042434214576871071419034916184875666154751404388827548271967744838993927171836985613000895228256112658101283010466689088969581478159819845342992265037825096090210491821640032166860053828163116514498822653094352729399559409454896900951525046711607652010657665193006754097122413010331953635374070975870348038594942660590202482275371779591058141427380823075255118581764243728305897739818481826124293982812718112761036678818042176242199824757897912647612782343569629652481966689465842685759286164712809148359702276824248206637931115483319789266386904501560672963807015093813315058315194730860996646377136491812776298082683623336362809661738282365860476304974862864667557723535460955449544234641039944542443901017411490675350211723493159832599534852271021879569278657592830105749753076062746522486687734089284183868986876324535512029024130056228252626062741966267254363167738929576532976463669385520003930845994350903126758829687855335809041996633052409907514589322135006540497672840761541066657381897358941747846214903047783594826521656140988298979859160325553651757809480261699937142643025371423082613787651022501658467492985358489445212750989486625300895421907428085669114117482352318374434621036998099391602562322886018493896527624484904298214875750153065534704060934481331410800957132840796286373072686674847338047809678067083573275972697998573772827105625126898381153978798649488166201268490746704439899586801440032642797751689586769861877686690546490418017516530245757867639229507852279661535888480056768677185724087163874879864077675224468202093020534811250535087968629832475019442102784103557044292976632831124938652449103409853421276995658261842249993280225938468234890400867797663463464144461988625258830143251448364466193596175501548867323362263931363098627841365490891629102462474054108931562417190408720788944753362931141361410768669512732911903857313676801256703103323962718114578791211645842766937199936991879977263949612597677471005283279130179502537636808732451570806597417809500082348395332515147348920998200419600462527544543254441776368396376462367741741174809962196027324250087195525863542764839637077906344212613910777259982831540508767120236836676264596407577437844805852581957976095968500157640205177016129193973942598210205990299663744510657306554213913559228828773281022836702901285938244156810500641371377003239107164945697550800590178367870395362084063605749976513615557188098647584827322156002836280980980026959406228818552207422172365412277478693465373403386500035717488585455873603108444085596354444313404312588404756446262737554050288969696531928910117214524035441532268712008754499427564154609)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1176138163659384336539833997884397649305176,11330085364787170405123304210746291969806311006,231611567785719554750599596459374685197323613242132806857349085665214654750351,33059159596418252840626,1897361958000046433295765450725165588646329966878599997983119091353606488546549433,297429254335577019732664011,85080896283817785163665322033730821854,1822460534305670535827316449005,2386991416988733892787251748730,411052931922660649335398304,231611567138677543126924493474068630867164290736097010378543240619175077617570,664292329748109851069134687923989281120166,51428221700625878703468709811690981001555763479856444592791490,1822439979614915722181572042702,1822468994720084232015351914447,4040782583748739252703300100060,28558900518836120564490359022723038,231611567704843006160070414286698419943303353368852093353673470188430518296544,20771693319791555742423152992591841,15543189159936380381558910572340580444876423929142539637763039065991619671855867305962,28272896451642932641702113275895435151695423801037809726745417388682813421,421298986363904156182241901862481979126835847601337130643083927535,2337511298758338400455819173872,960890934395298391386102758425776961690381285531230200,653316737355440173754587920650175643403734445721994048711413669882,3451292826877701480871271340132602315960013804548656123047800736751612,229719372687713364970676221,2535609513881012426525422100478,676472912438605710203788687348188137410531723699389870608471593406318334221729376961417417902358270255103]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 571177512344716716627812699988398999561728941648634818430371126642853125448322356033485230826921564633951319883577333658669692672884059375582430751067354449094582280517918329792389101339106547981569982656655100127545794193973229108605722785365099327122104722807965386146155732236631639915535395626279793652854933298695986690226363034284969258999687428753381829597599025138330780498572682762761837651490201229943747614321291286095055016799561809262740138299920457217358161695507263649961450223412440032830988358759764715605047516635397739699738003653116838866515927545232286949124354513670968334326830876894135756786402877472044775237715445575266141529337086214951045625231934048984515519196302044794767581784214768985240497178713753610136998951077519231808785170326695862569345199783627948286380152379465646656688448151129401016408919534112101537568529503231325636232336626677591722903796294754461162919300008496111618891012373294912627983074933413614464863990029879589582559673644267884584824469848343464272821276810238724993521198584270429431908041424240195599351285789917259708593282552943251395895180368025401247629901681762340044328022480334137222395904026051757302905617985223128821101646326992189560024041541944684878256595315317710780720142536324236335993152082654730100848003582979395485553508788254861688489723742307564693159821928813234260134180122757078350450219795322246509517232662961289743248418687509219239735421026871436072367725959561957412202000611659609010508231617959408586301414062336192795072635588452297542209961716747277304278568563264902248749632837435154097455669846414452750706696317922091704800559007215965115563265935817662042548627243947077270643761433695072604677507837738953474959485109159718542205614906114694761415222981630467118201039487143939965464084828160723566921809328367232633421688657945743413011158914640105891305429764284767168205085009731731928330959707191954297243693989825485704943484733222139597212995289245242755778417715928012970886845828616370135210621455092425553770696063341351625834678107077459953154970794687055015275087820196882908659097248064295663949218105004510994805824341727494479322560832469949764604355657808632680098659683416534460029666560639936602630607758906294654412883946032383268001210919584378331749364700561661884789807008992891312285085313441780049240856640184373297730174446173270689757890162504797754360202639597331013252321815124358351058021479663600278436060369560756512671018657760397429921481280450656525230950759756020711803831717495645470269791238640015148026424440845065514017510599262603609640552206494325382291398820769745274853697057594644170673129163416366696796829651684962326056527419766827302577823378728752644625505712923981813950042124961844809920784620133220046809611058708274082888695002841166382303431818600067081825265801206320648146220948649670558543057179889376671836653624764086428502143249326754983074325)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [28272896379233098526235900085049354851571377413674284103871485956557021214,162184315222353895374032518914072780831,1822468996195931855299094814752,3451281306939753963631013618508956265831178815408368166236311945912354,2287928407223778674625622417444,411066804432659228805177381,18255842529252478087832706872778791,3549170796561997864,28272896379233098526235900085004715248885986475863337583794439510513590314,950852806093569372071737761837,37340263726481544945711,309522645737393088470425648,149552754534597584625291024229341831220,573442465045205937694311647204177076283314008110982470384169213852577804231237541363766506106819336544334,2129479336930903436314551296080,1897361963853401403161073527268654860085953606198307591590033693260833717511692371,127330170293306593421241487732159335096717890500311987920310590294375380278272573752385635,63279463357779095919923212746372653191641563591901771119239280,1742414550713196963049249834120409433251954,761599071410886722474060931533272547364881667744602218666698061354443476987012504968088030648824894791808,513810151120622790387409027,27156904261108635738245,470416768303434130009850876876245257141001043111395733482308352455723666253888084140369195283241638773372891506614411,365111831775401148487540877,169105443568487394713211523280491156438513727059077788635600468066452485399700069362638992,22433835009961551110289,309522350427382523064328339,485475272508677157454781064029325891895495384623373707260173885588,296219591114641966700994710,3763492480381300654490329718944,421298987393857905127131956732019731397117112021321420527578816673,2416677798529620899475105620132,28272896425307627939345427172051474959682499806797438151282433482436812965,28272896379233098550797740223230855197255247598339596148522584410260676775,28272896379233098550797742050420139518911458291844309471421769833721536681,31436566948994058133676,1792741509553738363145053380785,2297839180797813474023931682995,5500250419085094422268252828944886721501121944533502789730532582138037,2812779912781391136855170031798,212792345033652725940265143,696981371100481599439300342064004983595192,304674839881480786272723129,1822452069758609631605758140602,3763488853161210035821440049340,37635645818847963881661,2337458098201018016699395514558,3451292826877995720015117590793403795275818552847875194549690373677254,37193103907133142900936,3763492480381408787072150282448,79750578290459005585276845782492143970182427420258303339536594,2297839181240535331790813044947,270825949157147413696127188,304685908125993219816988886,304685907621590061551493365,1043089252366004059282787066685421537739756321756550809042124660000085439464535083132692209958,4169533181028651826599611375976,3451292826878363662618574835852511365258712385652081354893962519683442,680641837828475275013869633627040556949875,4129922732009881348442291052916,3773344007291898349834795393397,231611567165640781406159422064236300635234829876038635462861227279103768306070,231611567731868778232111592008754131917727022334012840940253908794648787067288,28272896458225955599610396173284356545905004633954224137274250659409863065,307092691520710045159006618,11240915093636298879457312922622779525890449871,11240925945453656348662210170308577483378270681,231611567704900598819576656498173531605252773338693276749138304106717896417754,231611567839718433508978456711086042878153490280597631824183944346379878310364,1897361963742973407305551517377219421108755180751694865613366146031104891410096626,307103759260823717947417076,28272977357812211699321608205194118750855176500470383678769408137816351226,137389361503567804388663238689552427345056713941499,340174602311408299595002118227984064856944213377137955363533069156032462201343]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1316467236989862582533501990249473622109870769999518428699069739467308318625216989349071080466795226610141810062735225709744599382584016308446157972138367564125395398427275850555902270321264602965951204319277987041622772656700929623918534326731057781159408019263505120930213966082217849469162780225848899982597696775912767512333833695583152154023887903096405235972565847715260096474464023641801113382170556448071385222331645082433033472332547019595337526603366645430087991111450699389479687709881297743587807688418918973259516021580086270381482827769289382378895170908880841575843713218146697775568986539899413896671741954792467343167936508189838366757362573903013348673545405187355806535901354456474909059703278920325131527035065433145908570195565098484022948058836197482043044801964535184564324282675048986025640950680906711205584786401005339174667887907078406434248074856249935904761997818839391587613822208887240117880100390989925810151797116399818362026175445844431976697122401217972126752409780942796218603538761450676334318334243661874824682682260769817054953526557288489700576169355660557996401081497609184295967875582565334203636762293191885582763683450291886817422434474294642419522168656074790453614199301208977240063930699531726983845066996704630088802112218685110903374573264824361852216630047459629676685308912021059660268399061896373116523595300723448453970819594201244302725730579201427326664320260074296455562857350315981815272999412145544230347260840874158012864294802775592269255024413811436025025885885295259657333059041407434764182012910742323748618553204896284865512169828187928742179797648212891503754915483796733872520583582266194464105456124269032127756548741966573553373938131813979813358573925919426625360802353411263285872606617816490847699534378288066895082919213205846297117799297370880321378051075105516947467425035788546364653076025783385495948663854394502761892231788093159386093178221511825832411059182419444341611148215553092711701490712681144114626982117450856017788325731603276327290888662294038233602287252573735884697728258320044164825267025581573847424680739783288628511323608456557087894822789530080296183065487965756058248562781102879395686294271396512906411444690988415721830741131304447503696564698667288704043694073988134626455469832047435513672139076440031165268238460400577351475248099657000009250145526985637051501785778212149471271006441596045031388925044946379771920329039745125259148658151632391948264525226668630436660125945011306907202724996187947272969736877705535045642607898478862043754723540198303040051761630797208502262999202832590920798897918353561289053984476835665144735030193842183453506894523404603294771983636866352226641593600741141312953256269566153623746883108691473175471617833319057555798797264428339104180336225459830277557559831925919008660179359820435527814219120766420367808172787770614032536982055754981874615743342976443112946018647543976387914325027843320126723823801162001108301876246194678959257678471278879125902845730434396273273654166059905556113746005527947627798409488148074261)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [573442466780874677968828121147673179796373623222430465509865992171052959500663140952109794697616301138467,2307781390870665064049204208260,28272896382524509448994070076200720292387064193852372491782045466262151813,20121962888672446874397580663235206,28558900523671824005078462306886287,164839119934484665372118833640228299462,31436548934595548848851,231611567165640781406159422064236300667903930942442405329154545303143937123028,137391547058271010463544919638302040475769088123617,421298987639090107239059683181196383662882302753710892563756393232,12716840908984128279057541899578159510479284780194758493094502652776353356503143772184286849082137,1043088755285660558335399321582124033632886859723264420534137824077047976379602934791767237458,19960307762851802840660115499066196,85080734143368687593267697174912050006,299844891680750355571581784,2456268906358843221427883909978,231611567853119421418500736827514122308802297920081254480511626317883146937180,231611567920606500229698914152184533308865236855643517748534629350119043933022,1897361963300614592516911894195197421136485932703788826389799733883905292731589472,295005647186089372263687010,3591327907383481776861012244754724604792119253675520091308152948900486183166476072060129558714351367330675073414335308662,19554471362786811105965016199897975,15543189203358634741898543241632377787743801327268301826404270655482794569685749638009,8544983081310656223035798511678834037285975527455856605737165347579036444323398131402827149255566,5709671392055145262606748402170314427034280848,231611567704839714749172217954287331574702049503948251592751109106537941869458,3451292826878388038873579258406489046056347657108652865536621370319776,5709671416650406791040807536913847425306731427,127330170293302975360191552680637353083518038760739196664466689497637074055997438934557677,2582562668791050539396538041716104826930550160357114520813601408886252208754049732489425317791263150833238847947648443383,760325041470972544318932408655373579742372742015394809,42188542562855735250926072403733165681095593666247874806940855109418951679]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 99206681618291709468584580464098189877076483293354896518129212306231445528133846441044456652897129842109052496969802938485894006525638060374004459871499471915183267708827138500831756267643051432275690741454642648270188594857980592816541279034444476128094330256987932888447873521973622523148905626449366561566509541846488948405578609523191793428885600514502114360333423164334449425334421087388809902826939969764278969109303521954786359991666115178082118885730594349857560899113448872240308470493876992908716449900642485112437321085587414122814840770073189144764426954849809733547574637427916570898232888382814325199970585247807547219378155709819689054727132675517542094603464495218071382242593584008460078783240051053601267609671496954130794628944448700272875225062513405386574394336044471425246654036759720855119789336472795631648425629567594990083864999500670040675844468040147396870886360743744589422139385434117600140731958593808955658437281683472046342453014300645340837204149735498701883777229258651516234575345692526597674551341745438339997138254647728157041205860029576691416630156463896678965482082228202949554725040629612005408720818155897684286214171535080210676146704032864063565211717747444534203150896272982404171467849181478231178437259455098647847350232861527083613692218196034339976895626866211277255945525233186083085886431535611242604317345612065409972151572186618474575865034374114651077267524028968023052033447437607552151877887274142310951511505398076244023924217164391051993905087335522749815582180543155243004039532692898189315024103402912806001660201288508615061519080375050372265448139122051753624373854346007706499272454183148256719386613030773279726480069433546109643743502725260890036316867414012667615934701651039315642002612971853723558794998006360563994498355140588051695439692773337553636388468589741899534099200595521261159665446868658708353078243156687880182402905459451964049554333983830650018800891494404498877834848288823262590149201962340815425772995149238582611825968906951869011501235551702321719274052299469506307843832786332450358689682111810617605927593355670214039380068014404921314414344678385932373267619005409025794380227615090350575812959300536681385755174131736115971345894297331701919955534383491725756119430056210495771735114990659500421573488724807306308636771012912746974321201693446343401718800523260122196201597514399630984640941676443388799728418106111672086931136720832942516335757958729177463049435158313782650070320593250415733845957408793724621351510815477327163344503447519580560104376202741923310304378123609190925140124543148455859607390620787363539312167368713265008399643941596690930609905355840891794403415405110593743992142247607787934826215299386904662048285356826181813986147877998701510901591355718290737246866567245517451041827207058774988694975454194991657122327411845309113336460392489632805375384227445)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [259945322245334287285593198,30992789678531565876379096182629493,421298986363904156182241880079757467995167177560494413699884164215,231611567704900598819576656498173531599808255467958250453391933856147032679547,2456364414598060119278678221999,51428099065048668496888278475415025144018857706837978848863414,37486918606071883736248,4107749086650344634,307089590593983898610050237,252573928226992393678359785033706677438,51428099094978760438573969507119676907791755173481262068180160,252573928583635181723568270829062890690,3783299521305122723869572932804,169491417909811418566173122884292519111,257528356446190115055903945,51428098921375019065176961627071762842449218220691325614728394,297423793973223808626894030,297422760919513692418057424,2525653999425120277486674519249,37783526016212301489364,30830500685095894815801069962929366,307100217017585012958995671,2535592584787088897419703755992,9220546852599622759398538420189704391836503472924705727708,421298986658149287435459080732946289319144431346903358047320450269,459410260377588336681723102,231612340970128764290425380507963032723256877925524174975464429092589173384415,1897361963853253062565111196621556064574081503429576647013434117883792613773845732,307089591692989752648967397,51428221700614552065779395314074902444102212286454111115584742,51428221700627705580515373440338735607596658833631014508471527,51428221700623321075603380731584124553098509984572046710842600,51428221700625513328059377085961430080347584409101530609657065,35126762546024131372266,31731696813386354173163,305885979562621037255632108,305885979580635435764917485,27747164064665387050222,309522645737428272843039983,276877220524476501689410800,421298987540989448209053616409266801821539386667702725405580371185,272037974948632716422620402,272037974534283957713118451,1515418759728051071242799588596,259946208121448173377922293,461828407164722774384026870,221258367852090647583958263,259946060457416992473523448,295004613916182279050863865,1257880076069948437562737534202,2812717047605735539791866275067,421298987442864827128863471499542103509200547797937876881248265468,37193103907133142902013,2535607094258377719380438394110,421300393906005336915907909032397924228005194290638945076680500479,28272896448349713472276465091023885736484621528842908714356370727175628032,10385831759876785952599403114964225,3783299521305104720459468743938,10304702158946406058651975116924163,8276074915343750101992632363328772,10385831759877228674463770556146949,257528946796050270118880518,253908023169185266345754480522927449351,3451281296293102847440905772100751324654709156942514023783186056520968,28272896448345093525399220493981740715735272628033702800719086837029577993,20642754341856371424952578525450538715395035301466495710767744313995145718370329109770,680645826567266807663659115866879775745291,57423921912040299073468124618682282365844743278767936861037947830013241633906290904711586216003396706209624171788,14168810935221840749838,421298986363904156182286519686432246929981564762329274438608921872,51428099032127247989781692065363753930971255738916551865050386,6277856101159507589410536315640311646036726669636342162708,942937483754442571400451850088375141269907346016478486,189495696261288647041582195454510443068730998031079164795827729859431047705385693626967319,297428516934256595875505432,445983163132968212443061803647949479775909723848167790539807270169,309519988901836724865344796,221258367996203609252177181,28272896466445643655932486957686401723866128182843797322688465333864277279,34076963918455279836514418659599654,15543189159936380381558910571997256545661236756794622744766794128481871230523037394217,421298987639099103148886137709090624047459921523441555693810656554,307093723817714255209833771,5149866562522605894808111790424899906361980267050694430933164512978224,28272977357804578743611377635876102413712000116192115686871634836982769075,9343050673605217109264567979403348824337679015213107717571,231612230515215739594491215656527656666588235034132453970406224432771013453300,28272896454929923896261497530119165451157686517757191841996158610422277626,231611567853119421418500736828245185354235412053785818237645825547245829662204,164841553883064269349442212114340816383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 89664980713970089703800276428971745061446335949106100114740235006111265023894602067768373876686996491595235332387389373988499339583906104065026681182944247550795392331934943781765834896696885359182132857429394753945533000987579833294063587802303383011390396806242114599833173234008432715691042351699399578458148967195251551762245261612939611597423586092137801193016064062400202845840857504989139870992631183801334415951395337374689204146906222330408031146846096888603816795885667282843357918336754184419981371563619792399260685996222562477269638720477849901764306907058467701805463726115811503045536053013032825198869855369934115051782490010154228977564259885874963670126177203428215386084094263360202827908597948115503555577231815981425472878572631645418865686471790685883163820940975825525337045609229889723505356377725813524152730821339878819812799793975559065103184185294195102639940744095009556296103264314829893493314290130958936592516562246004646383579258201305422491495256543527079031312873299541193827627709154210139763492093129999792764811247508453654751422618236654593859417806794776642129808938571683955283998406947563299122139075308877125941647106077158709129699397959363706581252532063708857869531807727810645161311098448480279260542330771191809283183693211625929824947148218179558785789445238463341402876380975981747855412666738021559648682929179911190244902038807701056639542991960336612261437037376669479030445093663989466673294936190192095604409783048402546200939257867149870312204668212908027234740772151908854152977024810851555441242752030596536919350106963136193210199209244955966395880313166422149260300009278577496718219125458474993618619145289990328041875552720703233978152683624672294094672909906288814083633002197572019516108072148322277319437132887716044457330878408373900339230615777634312813194385635666088124523391572858688357157616427724081508866448660028362009240413751806262935462037845683364325705031158397597101118451631606489899211361620471908016989003149359880626136605121491851327639645863927343519883467609891979436378787476114041955116785771078459860039797582346877811260537205775408712035664279991467268672281029109361159020154353185973683806851571983598529037248640504057207014991138719745726967874381862586514996513706212768991613641611413956398534519508861360097673687307928036259097240233685709639596104595163220878286719150884794837567653886755183159913501938525488879614697610329854337246665173259539050129958555936353743569568276349673499707673858932480252379249024767165665470542281511129503345119655920667885353567416136268302428563234529154305956853402145984024619793494160375335799871799744798873690597945854518998605150218519182600574786364557031549232618793037018930717357800741616743323707845008878669157786473132406454847706584577284715971919829933373863630902633386090714013763437910380209349969915236713259080650247161546450302502706961043372587119085708874113699606412730529843253374202017850770418759863723729963053856450624632421785883514280464744155762217218507663823297140855776775192880599471682853410538542584780000832403881825738067671969168546758049848553919521)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [28272896464808173788832575866909104231504351549158304170508721111750846218,4468072241212073828,3451292826878216489174239856867696495713461744726755830494098923366251,3451292826878510749264327484535685580461194336816854438653622062327719,421300393906050252149690990997259031415410576243472145871117658028,421298986461989858204625328645137442449227524543941923344867043248,3843508142732664915007296696445382723536044904606465437423010693843187928964135114337469567719935257524425266317302343619,231612230515194348035246039977979642067215654091565569652573324373089741350911]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 16198063906659933080707724596525673770736043191742257079513471756640219907218115630166688902279308196603347735823525073389055882261074021210932449247259169471712918131761528474112349136357003498408691539650145180280285870428425494015645608711188621446026434984152041804830969637429516563743933047805232697320279287467925003112817232549101505130341784467607364749258913423519805753958079987552038649003576216718171166892697738997446329241077016825160027451224589653279585531773356976400432021424419233036112446778142294892997032856160933416842771449701817481051125151176483418016864685188744352604670632151860455136423752608303563075694320374878927887179894498994590095867475811783770862032051376864709110695967479048339710072167181969007564014351267390035201714539017773638814521085279681199756791446684293749254024505003421707343698701703340226905017846485964501683072352235489026347730351623526317888501625606670780531207385865596044351710821465886959577422758457943960063908741563448249957282373910145662857901793591647799720887107720059758904305701799456618425561067722905626392878036150678487991554743872602063338104163351144581194643198424335708501648589492234386184043151802220254049097138726685475928511508474930714154432186141685696679038781515671667429018929244282838411881103251941703997449449185734057253701760718383151807218130081906574705034129232846618182840026892103069573098100734689820835042159677176408063667463010323391154778389234435687023207980032470567508150489823157623391251332382742106653334468153747602932072089737685285333426146058986210191663024113142142502311036476721370110797870685638943973115247426755893582122719982577697607122583152539666296530826301084457646903758573886153794828887168826040201719478117331831440540647707490010408710577071139934015800260144463133449118093369628030807649510978676509421970644008019679374301869154281924071477063877381757669263487682683383760456564367337703463049704756160692443207768958157477410364819503005124500088463782316312488824908964742535421936438161516337866615187409350677546272291973747285400794080587393443404368678867915958914906355938607220676654909688455318299784858527921525408612627171015168640482147722601200807481584823515246408230923243412588728217946267377343338211932737809014485703657989597612261364706007098328284362294171512152563392726934252830129633591704397534992637490636626361640308404643440448513259207146054922954516858065009676084933332797581835910049634976554380683399101237904138143834752311230948477373993047729257591650335742067257831457380809484429410101433056889152399290122318779760299755845604508190879711082280835246364384215085056487928258174667018982944401798791618015493670238961301926288565937168315655440540758630233822464977164460831064045449247367949437908556467626)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [307103758792315214134683679,231612230515215748031994956584966786528740793308102244048146148629385384470560,110348280337824833009084591246181799307020939503651,1897361958000046433295765450683258855671537690038406096773289265761188247339477028,309522350535431527503636517,309522350427358332196890663,276871759891869938404861993,3109852884902137712962876287018,2505817944576991537198062676012,696982702600533162113296851814684260575281,168827209659172840849584784583012853811,421300393906032281160182960882251069355786283778451266151264462903,2535609513438380752912012748857,6277844108074752363631506691055551719236595460445796477081,28272990841080171029762410180429990528862282380078781367590485334426560666,2297839180797813478421978196124,3109856504005696963595315095712,276871759909884330202278095,154206675261193696308501428277889607888,1941308821377711254501098432721,1990845768713845480738013849810,295005647204103772118821077,295005056854223827994552535,2971186666981141018193452116184,11062432898831980218331078271445731163699849439,164843095772086630362388716330688981216,259947093583189105867466977,299839283870510164278192379,227305210955793596410341724,124962361269813437712507572271389976956,222469359995307095705201022,2297839181240535336194228267446,70455412472758985807693058785398696375,51428099068041823850141967651571554088928883522514013253446107,30911660040108546434440618560203228,212686865177167964631703054570679609821,2416686261748444148607893678563,127330170293292122281267231595873762554398921835858430560736133313490265199004907872365032,2297893584083135722607916263914,231611567731842444936596763026377154290705024987447363292598710823510527093229,290167877674017455007476207,264781025523790604961163761,252573441449161905890641610116424444402,163514354633383330987262670050824366580,90623271808679952466630854890456667753710229563898,231611567637485928034198157219552404396464390770180912092960127913895641655805,92815345401343980599190214345792112031848528259583]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 45986964412247945021815680890603089543503139694441755370868570656192770792562201395286830125838159980714864321905592376213300738930130713752324328207681352465249317301393252252175293318579160133850491159020516748982948530479808852308659661077009567890909946630410635943252299463535833019856986269686719157823275210400037055936949828273515973065651324942402315777746175718146160581957026487854374423644791025970814676335966609082137152160544530728460148892971432381143430558920635551319422797946152973292059186704255670004754626789764225599328960554603082473702809061502407730990530733094706731068985409350080617679185845463099109594899175219345534235648006406398640752660376849889401308974085086614763290139748983977402482316627967681324240505641008121387061650424385697414984495449778018213446196803126595766583582267429222001332475385903179839138740853230531724700255510455290445626585135559426844347037652504477952639587371501931125224575451008382070999851380788443152963909404122429950056105150127050269895812260277987442666144471477515428277016228870218172441444120462083631777981468863100025806878687323791398712792822298711039149256152917205049829076035166210611140747494113727131364681353583681121050597909625190717003807455436261476054637733813019248865890696389387310276107299120792274569424456810404104086794062487618845993206445709262160064511266829551308374292873333039559024841201057657835847258878812379060185447210010068978470537886671954023749625216441962258746072693551229843109986244424006902856694890460466149837412102013797423676619419414788569153484719886060918445594918454640094214507030898360774939224108681711069313684008071297519719490647152624953180449190133558933117838989237682837420044607169305456901480851823114606531552937800090345197265782751323315164810303210294734733496284633253530846204411632763221360538780183650653594634425375605563144226208499314230719388383339000018480481397944838403838377731699511283066928647933417445444322018941419672395642692503279958638898942540703982445567019926751143332379209894398339067237393037555056487358978347442033782752312303596581196411451174144570149844178366960067615223998859566918502524883912498119321917611856537918528718922105163549999606838892610757671875929166465419038120477067923346202217355173542693217343145722236220131303198251694593034059436557329073803724473287938228183691896673297157920685397292522746710746327882899076974407535510085002143419948075359106381012045863318429377290941386199947069183338915062291678558365953208267317870914373240877466054936380218447516303555513700310768744565830345923861530252670520557079708203758179684836747575216881594953581621196315116822698254299453435864945550454658704057776581042084292226924876905710521167724393717122731198264143196589210798536448183339179900185871012205710155324001059808269708220246085217592109435972132899823528476494712757901048243053874722734865550578535946824415156291046291289997995643837820852618346120826238312174282914710605894125360)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15254194490944023158251888755452440,1822459324789465032247671532102,28272896466450464470065263928513027610142989401467387183842678278613543497,28272896466450464470065263928513027610143151591395392876927382674926905930,231612340943162232390752492664705361124483601184774033281039632438695327345238,51428098957293614188898813566033482582903371724144596992567931,421300393906005336915907909039709489530920568330213864076905196156,299849023030805142542396029,421298987271147503781859301793920035703121741564029173206487050884,19797731541939723078021076520544975,257528946796050267701947089,24340010752750362510993420037794517,299849023751484439162301145,257528356446190116398082778,20121655836005139441314559607352029,299847252864026974766279391,20121943068332158246753002627836663,3119739471695386651181347023661,51428099080012983672300073789931255801659335546257265956662107,3451281296293102847445290990865294701675343982685811693621823365098332,6277844108074752363631506366437959226314786881130353044321,2416739461273719729719708134248,2080014525801965721247528984259043729517417,25714123062379106940205468937578015969137949531670887547480952,12282968542312693418571053115512513671850288829693835963514374348067250440119412258811533376826236,231611567138677543126924493483203863632254458881600259523531885179474964327293,18824027328157957710566546867759998,19797929612346304102956218670295941,3451281296293102847440906039867606661349080437153071310226882591992710,3783299521305122776650426035080,33507798548936882687172607150041999,2080014525801965701908995551081076813114257,577186026640394930730451489603182613703570,231611567704880852764888802025668207241947510704204008634382811647545906736019,1306838495002627783661404677102453683694486,188755243744327666796628100949362486169,51428197180681148152819483527966428681544227569076519811591066,231611567839646030504938252677866013570194662599383107830138998384155977231338,307103759765226876212915179,299840169710542469545274348,270825949085096420218547181,229719372687609992623664110,231611567704900599221360213406905515348019291737244775337652937779632315214831,299849024255887597427796976,191801631575330536799269915502197349374403349798002416593230231142204965825535]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5743094548228040742208617800512796424221712203409151168794052054195629658768330542652375959058368143332118071075353817477901289905001673277022014111864489719153033720264595577373323307620295730458783546496777773206436810740638367761078459373759720433022843766846094215921268614246475685704976950581128658702856183240931275436272128546908881734345696387894826807365460471951243790940657299872867578854682921086159542572916837340281997082491686297638994024271829107701580970056741435129200122251902647755713282504052456649614596355878797551865471187123124782398550928020104035434837580918164880323596670999266989808787222733055405497499137414788089557879577962057340598107410633836234198115957130514434584598258030459348000099341152837685565279397723737258479667219729256629230937921025704827000489794999084109787114454120087890871945382510035302705441508826520644207642316005628800173727868858156903421971369018463975548188656545585693844725106213090843093779177181220752414548567761688515646557798063992981378958530651428512273658194640235172477922067634456932059076463763387841368050849060609266048186249025000827865034294843291740373000427387783483091100860794114942845463131490173806235171526994114527400682737713505438912659035503802474894353160381610299250862001747707618799151832137082072093993202037958478264685846806058918923255781849677523413569264663445031179963586259275171346028609315806282367356495258510580086200486893044335875252129286862375123032998160800948708221409917636633199800882200485326003437286790702468262200423307619345664966942528657225201604503906326836399777159089365300522402383126005822127104847285826357451852296373869098185559518831350333770347702602537993587752731847186285825994930636325104096761112028459646303420972861315074622736439383813555628348596556740832737881508294476388423551128803724201656480809640584541988341202190664883809343913572383363754968206371314522844953752738227499285292921530678377761506086464515437877331847696521392653230231374278496496917148161328536955742198811106149838858755921653193689493717418887334516967795344639869172430332135964193383924700122582547439105243740145451886396729825883011448255724966711274194327017454960825211569472207359083840745972234622828908848331938153104732499836153576334805087524047391721773314723659102898083006989784607994077203558908709139682777687554443403891096776347145022474679413773267907224147432159160978246060505224343373327344371882737727932182516938789631955534008134835108881114676674720946672986915688562995582538169357898231219634026223468094427967215890741086544924880722235187680394074080869497139801059718504311982777589788819020665279245759769131204493173180515334706850882136783671505239676157018144805410166449744926236637884851038802928802422053342566240695335782712294867844558895627575971635608556860866233463253510316822678224543691843709541280162140019825446328246553214181526086062352608055188077534691551542647676252338641365845687655273727416494384534153649607301)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3138889131154653661585979077023686343558736944697031470194,2297859734160060405607341796467,6277844125612950428454960349244994348282332989506089561566,51428197180681148152819483527966428681544227569076519811591647,2535607095586705494849663938016,3451292827882895968009377457821129219836151123613877472690566457109993,1897361963853253062565111196621554602671003534369668139387404498884869843663629808,87498573974401787387896701356580812509016307099603273162166380514138516176387636902328895431674605044,1303830355024364402709852179237914271517314787089348523783070103356059762851412612569910652415]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 348544698625304580291163087507026400964967147432589245780601810098283567966122507722490443376939903203532838906359721583975950958510655766253152297761098070744646667535619315921143756270558845712031194061070212026549424772422232383367410965666760992271983626158708943052017664711190020619825519396097923556265613063583177641851630755372250636846435931561190091540113578496688361004610504187764083080085443439700319872125720802475887537107150252219856753369087375544975243019750530022526267867301236196019538960422376704194438608224490770591525914688164937947693027828959137078627186291659970463494930665299545478808585594122676406041609799829472866895995735602391191530209257584502257849622105638051391680901542079313775376022402748826045841691838083165190769655139908372570418819550494560743355608118464391038012171535226571760564032033555548681122833526380597951686690465315227580073403562564639362913343768610779620715247130817564695604866589198512619353713155068427670516985697841279754840788345140421384367817444439673974965552006268801160553918151229414712007062961750287585865246974129232998302684093782953354046590542392602778159668066132322838788170927659472373812215345281351731283264523840137059137686781438175678980034827555426694407581314412185118366903198856582258639791936300406809260891235205175848210216112833533146533268196146636717645559964151384952501836395945526480730349714729330393347881926097913262602451500189634703796530021555117768347002477059737095816325287997929147514225051256434389915791502648993021730550034319513727664035246640199043559271126323799401302577585380734445251636519675742175715287987891380934378434762582082960882641615678983334806874889399271680592801218852088816943838788818356806339195534638510093547519739440277535703514533742086484041224197466033051996328102150290733836742959273830180351488961151635235212375494638530309847492372118019698405197349949165240397860886538849715620500294846508457485443083029660054943588576726770261274069698894469311283611351732351285665656252319081054126360118816297654340989736719732251353822429172636636213918639687762816656142462095000636053235942616697603758927429704579330926768756810055819951982504552838312766151373034398006376912283485039600918972233561359419635581014917364936023373141784569810521180962907182408298704155507939184480724604122493780592994122901142110842039991591473223348161866438548011729641458409374657718085608461104070766897850960195341979903084678482584480750199358220688655110180322416728515813705251772032989210366949896068663579505467079430899522902808817582617850423776992448656177847646921223258528268533102282178245542570803794118772844517561379903422159531226815843929287098635395575568704202951711950112372466281918541737)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428098933348371362869307465425064931191745175296679932243597,328834907061401578908135055,304676020473101509591969488,421298986363904156181751225569776203777961492811709881610890915554,3451281297096620918412291049072888440420044287037633806540505875394283,51428098933348371362869300153859762015820657079429473235808162,421298987246639548480258116463138476256819628907084413998275145686,231612341010568679871139925279567873471223794651788034105748988381513223417836,421298986363904156181751192842182046419409061829674494224326864879,2118524101336720384422855587425983186688905225166748977220490153761948804861295373986524577122108764792568289814438384144915408236543]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 886459827917195733484438984843245346676332517671244382132608954981499703676816835003662565942375344857320248491243585091881574732743975845578681376656412761473801712817069934980170674367123141026510584897549996289104253714599800160761187950225340706140553245108567648418257345168251776665962996116044144184409582553007590080656738632729439651555691258389368352436954552719034710649925965623767356537254097792963083283733283294274332827158311198679518649790221113197379825520451816909247032004171069892375007434872843555132420790366772134607649979926980390829321989803228772776345513814443162086929612981119301198562737327131479574123536300722058348692835795804383946757648264603237181738875621201435462953370962355696391225185022783463331911764375521019037275750320391984234790777196241074723073508697133625743907799390366275542520089677139598048517541054640805130598702283036406314939072353836228098680624805102391441210063817081541780769364016046659736730989189135146175530628014335325191860716462616597536494974853987994844134299557030183803107378552651172194706624923704759877493658364367818874955510558482011130128452162745710441509709353746916556321262376825519170416764973962275890678628341020391627831524759565022733993163763363129546548013834976933244861305638485571068850494429830816455024109837979077033077746539699161137381719806787181061399449616560148575428762305406574137760153470409732593881249041683462098073586880610085395415436474569542410313804626215339318469234136591385602547724964538102922757014864962988972999048108574298183665153299593443731064070207576695800605240745212055684758053459981664957322998834189886716400595311909015465573587892239672113723209307330018642519560628437948725023730090861560057511500560959433638589546947948445727297995462219569785686190369939884310122549967994644998635324607794556434624863490894565729397048081106711787269312636325733989560828847845678850484648387106984685688544336935185214395210203175203706209327181241063112528069848706282270999668735206157077267724171429104380857494911726859832689976324528961714000223396478764400697193048816345939437283976155421730087506878945930191303690300997368104785971940787980833299473799992281853992502315464661582014805744133020840097326371329734202451256925621140506909137349056854997945049908535915059988353446991493975758600764740254459410565765522755209605588693426166141045059446421362041237688398224307494020799285218878914013311886619181144077589640251147892895999596796358150479743764916921121840233778367002471211849709238273380751935016643056575667229030840826741401902246959395809025164003196152600597462364614901325567006791368712041208536976839652096211391258316360469197767263020907869662206683519537048457990327621649642692986587485696900191093192)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28272896466445241872375578226104110489192191374136261256901765088500691115,2387028896198043255503705387181,61149518437970387446862592061469241518,766338392098968794388611616996821193537627152704254220,252573441607618231214372233678394142990,261154690966963866065613071,309522350535479910310228240,3451291182378338793485852434614946466508581991313930659728041301684499,2535607093520453959427827052820,2060145021258005580073203577110,299847252287462863000482071,24340010744287881575528233357947160,25475964284228668315058909844975897,19797929608717460338546900405563677,2387025266911773189790659457310,37192959791947214532896,23041778053986332737620790573936929,23041778053987071111786897221497122,299847254161309967449895204,304682957223349409549300006,297423793973223811311677742,280497946928776286155485487,3451281297096620918412290781480283599104468740360064808926481883246903,2822658050523853139839573471545,23319422840687685447995,31731822944967077966141,309522645467177119419150654,379619974628471217819824447,213349856354515998466567698872810680646,85080734143383199721626390246577942856,256315592190391944733569353,270825064560115206143390028,252571494337839955330280902384207966541,207956492793932799326695758,19797890041791246993900453969015119,23285474029140240721545706242748755,421298987786224659190420918003093462405057608849402238115414716756,598938176717083698697919056325898242928982,14686138447473002321983193708704088,253228318989209752806616308317693292892,3109856503562993133414639055198,421300393979633971296691177731922706198475204705090345048099172704,14848516575010090123745772657062244,15543218856995172553572179730262899080154498073086681957554469189419539793765930545510,231612340970128763285966569062107747034007379733194504962360394878458061042024,3451289535869101867720454401663811954026331152048678395546033703530858,231612340943157297484312914227658918425141337492053248859255666575213497069960,304674690433802035743044002,28272990846016684799880571075303089259752393988792565840744535309958427044,3451292826878388191538752138343292577248637160622957984081998768943615]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 5165725137896761686165713509653538808304697386467501411424897702087217624357745996124056362998314990580845697693108750920952784323270401524481125192726913346425337149525179384038523204884601032269529998934411297785082624676194220186125132048331963761076851647533165390989479277086231263025017886414309973367321953918189690129307084754559485382386552628402647247523561725621707931006824398199374176402781862491167409323300725483081640539748152534422708709315440370377210442134566239357565417399892449248026877332686594027256069294588893407679143196322380839010009153321577251927639391422576036237430865734135882340213011982553717682590430029188734907449568872176126937429426795690210375564308396525331354303915929748021753499105864311337946213258683258878230216394667354476287047282166122013893108783176387960849072745984655909578536410618021468556100710229178750141928256406711025603440765064123052285134838694277357820453208487103919380559229744436762769655087091964467928726654732139702978564211983956481970649229521732001306702704897624399312610797162834562277225644836761415803401520770568146991922324764183890844425648620971955722777842265581806695783978454132945304478774973423858938983644628343759131674258397163378592284025046435236739814301303902872935150499210045970978189463670930321641727321288081802313520704213491103641605926590754975002722795169660322094083492396594065748040939945740440391381066818073843062818234372082717066996177699671613532583262933561199584903255503277031542646731662630990057011165849595019177331829415793416663040982768819866751798691835322201286911645881443912413880309064958183799543632265526319413791523073820000837269606964420698607268809655451812925871964231286589038576470313476274855046659113317028119983237892659174810950276550040355073399337232919384423555777216356913511549775795772820258408079724028928119191574767846792729421680239105159425983312075426317782652045124678312249523941274886616188877135308501147041802077524587447435025727137117106709307602663832465201686840795827096101531952149665454269554053926148603567436617931612879736782865584626121676530777222893110012352177388144856012623953223211577210519254121672912976354860496902343724784243541106012234483701359415593522319561126210312410382267221148959567941582561593805606528878537044535746087678114903061458027582990316978080757778464194455297877416885837417023266057043304126198199549616969181384363626029157361402503285512835456622598564334198507958267228202742385107953992689034448642487006471113319165211846917437282956362462731040858864011975374939590346759839288009618828410560757328977078000550126218752896205730702732467597711098468587557842982470829417592135641597264111632233758638760416021747166701564795809396238990083088462366108763144773920777042950342552283471039184116949349821836083763668198037647074595875468081531931294552742096654776461570324793179424577618210954991127931416154246360874246639284446044204912195171875601653489)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [83086648750900355681845256570205647374,212686621728792912561844270723289231903,6277856101159507812639092978310375964031729455457528361652,421300393906005338377498765686954227913845597947183935168984298380,15543189193410844082394928653592047497496154654649312273235232033543966593453269103509,10973262587139491819096032550400008889999766422,421298986461989858204625339536167431531307219282234473745908413335,207953688888859986975142808,18824057038719933631408865756591001,1897365583129037326119181340243276101167981535572037410526600615792425427041956769,28272896471381755544339196352702838843602880787027495739277283706568356770,3451289535869150907565704632379983795093326164767656884728550956905379,15543189207885849142456575667874223341408487146775170840414656662407734194028321616818,3451281306136554672690063174853054586119103236701155938541133785641982,22068143150339657570100711254143999]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 386882028092948201854519357124960958154063132464342294050859240105202579521919894586825532291268607456105585341530254360282753504477462697693233384280193788104437390231622693295168733383375374149402866960953484752252966340588616919990238071873649041774620732312741059570332909776869891105211918201242618663171260709733935236708854144056473561986384283324696140394027965247844285159711845721415404175298980739669636521881638717035440096171218891559504417648630398759289838178426117570493344761170153197078195198010377223409202998957920742024012049123427594039614880186273810674048024695792072734523414785524541453834911292870436532057427980263321378013986828520211513463816833904639265516781841801858243466442106435671278774082665024231694716845497116891779555795608238035680225835889440359293431435863145336729044519206006269929022724817699957205807740530361618331777635992880136761581034907078193406730268239812553811333381886589190823314203150706456371814287423425923867438426182258155165442001027470983585020055372009344064352938592276630860060144024850918634901624546378879149231175146062693268665491058029268225505612872593642809905855637545619821077796675606439928912147716001043504075625474579111714214822814273383528395723490488137604851709587907412679388234398033061313347041475274020001371948661351384938863716672810769166846645338092943038169579625685309115593762712559177697100402012364999588189697662473500544481867958044538629320367054792532211016492760366077104242417136038124533361604650671159003280809622822550685955577083863659224035418338797895844463295128775431703478919238742289311477470951843350296569955512197953004224174641151418720273847522340212432102920916305785370492163815199791941030170245896763547678113646678828280530263445267268095991672986889266474446486342104451309403064761844353818896157906045397946730325705562808322488863258320609219340502899693194972004874987350303361178572942114349613041674485604325743960817427225205594043739172364823479208361641620862360922796334160778729569117250795689878670827607321078190904951060975807862882336011218138015126258915384192070509249271234092598559891152810443726057710924114349076552173584878936126104605534764177966249061767086846700183961969567470979279923368483188544381376158042063955312315774393999532270894779387412447088179556968766995556229432436430108977427175757139050165448949548912924868060251916762525216454483611446713696555722531066656012737702659894140061241008850523900406602375727771706229626537879703423494463719491273845705145587571122943739114958903629929670974197464964017136285910537448389715620671552724539144850867898256286603110794242604855757730119005579487089136413462959994989348112448180162490080488864019679604149853636695978777558661686209040690353890790992949599284489137967872021630589194683011153302912131828302430125462553280354275935363581474)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28272896466445241872375578226237914960383375112985475566537655257536574726,3451281306939116439498606352995606160139972017584953589783518570788125,903974209010588070967430214778590519933714138139243807,309522645737428285191501093,257527913670269359289578790,10304702164988673973479284363146538,1307904426612338266212427862554229594297281710837816188971993417102301556340480405153031337327,1284127959085864535948227415447436523768090393555318133,11330118039871142568258698216624791912475997558,696981373615817339209939120385329359107449,3023906820202620156588547813144503277185046923669575773483171143997055038231852411,6277844108074752363631506609925909664423117144316120577406,1043085770617622645980835561589729056423365059810417935040490823240594720668823183491084727686,379621450331966111025313162,159656302076701448512259260565701854790569385437134748724925607881984627782082398137824666,281709381649680333206664603,33502710378242754950556,51428221700623321075603380731584084923287787859636617521051040,51428098921375019065155178902560571735722442642202073871136161,3109858921119466405711731144098,276871021986040802896426405,473917517336552123994420646,28272896385815518563636482160421417563087894167112104618068689905611879912,421300393905906562789250537289573802656626046249102142161906021867,2693836112304666820140830275052,28272896466450464470065263928513027614131078967665384315683891222783374829,3451281306940023682846206014909908398409768517330283277740683660539380,6277844108074752363631506609925909664423153177514675713525,51428098921375019065176961626341566288233233551707298957866495]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2210692053780658253019595124709119525852050284535224043793587132449661002723686729520599701725133510253144990635535492480614235460522823756538188491873778275492846702774625028750828277327591998579834032283917776492782604699819311079828391769524862320298059045471498709356019236732805277689742077021871813926451871139785635033902415891003733186136884547144961100653895879925808671066803806641822505212230225642722788686601787181470547959187268923605290934735362091817118078754240976916161952160694957094891078843950044274417657655656434133400476003380811094744329977296949019373286443619044091522970687579017127765219134585581469802940416803211634439953051548405554955114128533087786829686829441086766090808375101957898413012003738408420263725879232678127599277484461178456900990030331071757319930252370672731074276253190926912601083103515129720771868012517851320933655000761716775109004845565711093459443678287155972225150305643421459070645485548557565100822408554513591586201019448986622517428491050320493440608529578767054927393640354983600283706218247324277795339749998111479699956472413896910431937998561814462558865023086690442998668703897023661637685148303523017008339853794976120223610037710498868791843292647880228148675210930906623227238517030441568552373423527688433225934663591230349416824692994229244171347631092181763346177245117883456844368541294562980428388901610460734942387328251310101931044662072981014138434119146641582973692774996639470295392756897575081932637152955961736017626041587405771078574667682715541628512129403677924179639091040058800463104380125735626834835076719748079102832434681007763038294325389133811412373557612486135535694396837240788177898943860055761300576845052857664016645174525540509439342651548155911136674237388338389051487674052380850992299834812517217635727909930678471546326064227426497766410997148988658382612345292488502240880659672639414392193069748835079690607004653138768446937849083822685249768854826145497062539264430110085818948594985812394514860062093531163253309843279649533052090810737151738403896593393260841873866025704437274556416536909051929695679818752214046457796044225294734249073389560798577371175907194132877250434465866827122617809726799906986693487138170211268189733456215598951304092361638815047354576162496239334182193161191728733678704878767045693859662030045559238415131417472105580932988139663512265805429596168626597119474853035257523217981007683934380689008225578349284060083963351210744022339010152292981963938145527663593815100108400524108485145078831913979472498612797758077431399069068899023532934593165681810847432094863036503812353950143054875646220154315280385214597289441806373265550762020057990420483192791876837390930071027208913165321699101038810597175506721695750715882152941640369080840642967096387566749386174863818899575305850873353913303116109467347672478286282525474001650547011741484257490125072)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11330118039870736900258375333520554983353333251,257528208872237526721672859,83086567542028948170751430060726695590,6277844108074752363631506366437959217460241634957175207591,277154422952923298767151708064971568810,10385831774383895787981550281209516,766338392098968794388611616993180986741006808006244014,51428221700625878703468709811690941371745041354921015403001529,421299992171395498041681651799050717286800451675644644347840739003,6277844108074752363631506366408206346179849423386544355327]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1332887025009492720030418236678845312294271233043637553138473633446815290198861906494806253723305362957885765757454978804205490471836199778195927120822031963448070460222700719848880128617809294301399592923959803511061980417021985594525113831204484834187775391063149362840360229471550298212172423394246333743341121259651348527095149882290612300684205803639418351479940563090270728269782226391375450200395652729326915329734584035539075434748703892436545622838015410491193595664091146915813621970909039866792408475905150469652253444554280121703697726633354079911869205540579494079812211086664104861550408923248735494427035591843174890986416422105039099467710351836113260421831428346705672206607438963360728553199156189388249969094518427156587143953998539139424775186702068297748877647022433642233617442419093436308601787580137953793503472685721839435645996723932452812532970037332643410028799461396255646487371567431118861817192292264627150120967597946154200673734832037087586839533566450900523677246629794251565165483836401258592911097107966528710250122347956053203875031701120571424489223791474318570604058666025366300256941162378354103815557218454181463962603000208795163079422075474730829448461165983469481622128623067464843755664443251330607792110273113491197263512369302089424086244725917863849243732491368296750227059664743813013190368787085014756745534994213877772293195861936003711428191390656169796327086051559036891903145293786795519380618707375639936075341546338638040459174639728286403964958048120189596041878510355314628790677856673686473038936932130585058548337601305085032467166073744355025282179013222114906646573458213152683226054939226317231218698599325425710659964629473728413920918405982818069977794328644147557525707148551413880605129447730205676646349375536357603514573644695381000257772102708051827220446211837825940042421664183765516277073059469860043501753726391822748265465265530277856211157735767299169236000710918731837124637320026491726751390034015796785755541574561106356610726179305397867707763091850410504685821572960162770185292824144400257936948841733499810574976052727956353499761398580482324490818170630973602416552505711969249113544816629752984667232174500379641632848183172742084677133744083242886759207563260696238677277057744332973922470515658084663299172356489718602261509210674401518762459786892693455813358260837810901286318625269825347559881650920864709199074837845875495404259747417638143946497939451650890018229418247589909623371117975497111354321182646286657631279378573243912797829418252250056165316765378885671510288898736051132112729578214552845544852059843916096240432646330118649206773892858026680999284226365713567547769952901488736327092260909025739986220712409577442698908045343939832660661295741593495028658773717753632926853968837503271077729924000001877832253319207078034858008255999803705481577260439509)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [473911613621687650901112832,51428098933348371362869308130039122244771567325453404961945601,34535655960183509006339,28272896458218522603837521128792788868989915925057573078880682711494604804,421298987565398620980362999006991894465198382903822416004495882245,421298987663478335595779885941926104113673189642858579110587709446,51428098933348371362869305471583041529958808954698570742544391,51428098933348371362869300154346609174577274609743488873314312,51428099044096581024112454239722441210818333681478236449454089,51428099080014445263156724358145276381051815758277543438759946,51428098933348371362869305472069948119508718740182815204096011,421298987565398620980362999003004210477843635285110994823654848524,421298987565398620980362999001674657874355244269638805376996390925,421298987663613033798325896782159541151021355210699460598754621454,421298987663613044759588176763931427678657600582822108018248693775,51428221700614552065779395314074862814291490161518681925793808,421298986461989858204625339535502817602849416680828569790350014481,51428221700627705580515373440338695977785936708695585318680594,421298986780760904057027903522200249697712487339595648526822848531,421298986461989858204625306858424435895142852381648939599111567380,51428221700625513328059377085961390450536862284166101419866133,51428098933348371362869300154346539822129780777311623504115734,646734719126167322938265758045192363929981783223188570873190823963,640152700896882498769645881314962961910050839760654251419796387868,659898755584736971275505511505651167969843670148257209779979696157,666480773814021795444125388235880569989774613610791529233374132254,673062792043306619612745264966109972009705557073325848686768568351,35273525729731376756771,421298986461989858204625306864406853896070993756396444768443217958,6277856101159507589410536071419476516415033974230264625192,51428221700609802007041217261599992721265565353977923083614249,3451289535868071919957456136215553743158747718268390219494753160837162,28272896466455286461271352266345527161788145993958829297713496515635230764,673062792043306619612745264966109972207783217209466627788817217582,421298987540878692326508777267940375164256171007933336096491878447,653316737355452147106885634775421765949912726686065174896335042608,3451287890363514598751413936568646903677668310623029932719357792532529,28272896451636504374552697325860526456424082388739799587776338910428182578,421298986461989858204625306864406854351632928213416385931320932403,34977837320018503055415,28272896451636504374552697325860526457753310384524715460680145970708527160,270825063190952745406740539,10973262587139491819096032550291913697477965884,594078573291888729589306744203357147770534235522914015246035335230,3451281304730189632846248180056626676816970397841679578812592595843135,3109777922941762106782305302608,231612230515215742808367304174508341582209523080323586792040157721965106214995,28272896385815518563633483888920038571936699543360814468952797408900823180,671417287485985413570590295783552621871185716047462226361385400461,653316737355452147106885634775421766316375621525492847864550701198,646734719126167322938265758045192364336063595613664966083332716690,5500250419085192507970275703058863080235002509179194662141812406139027,25560134975303189874448547066463068350990885721309307651514652391900401778263495096468,646734719126167322938265758045192364524249826906913795959293917333,28272896385815518563633483888920060352666962993545966297462070318647621782,28272896385815518563633483888920060352666070508099864115738503109967001751,28272896385815518563633483888920060360643466991187746581473789785532184728,79549711034928093391690755077253957033612636959043121211947161,28272896385815518563633483888920060352667693269237675065190731729005623450,3451281297096620918412290513784201013529061780127310701950907974596763,231611567192600728073285500018034071154690280714597103234326680624442245036189,5500250419085192507970275703058863079910404717686256818293670738311326,231611567192600728073285500018033446706610108764013461424778727899643117484191,10080231911519497744536818042793468004690086139565185795305455131854081202719287629769022850513056,3023906820202620163170967850542087081011205390181037279689396840418861933285783715,19489294687097786527825228607639571767733631724071568458990614743434536557237924149413,2416734624242149630103517411495,2525685431496448285460685863081,25962752079892577412447866098563243,252573928623278292400632431446867753133,287758586387105632583104686,554586463916179784577587483821980735650948574747708098525668718767,421300193038651030415466094552288683018006572015637634051992205489,231611567192600728073285500018032956035761921508496130921780954856801147042011,83086567492464192736482694372107761917,231611567462206777164829295548508092844747816006742391199168234797156996659510,5338490739082288669202273612536745295219584344614133885153437356570936,51428098993211478427943083683238986897302910247620591590750527,162184639830034396645680959728705976641,6277844115382260550286020957426634137276593128502113253698,231611567192600728073285500018032153100033117174006519891221919114975942687043,23042055367062242984571076682070340,75110144357079076757814538012160080198,231612230582627131222781442229032684708213424218973533442737837173186216507719,2535607094258269659375781165385,309522350427393520863951185,231611567192600728073285500018033937323000488429216664385945778967052655966547,28272896385815518563633483888920060343361474537605451382044332008451225941,2535592586705766480248910166358,2535592584787070889605378652504,603951600635815965842236559298701251206512463107191889636268882265,33059411797997385595226,28272896451636504374552697325860564571372247523295490058156513369072253276,3451281305533781266592364841972679342255825046581945263208408873351517,297431321127621364546648415,1941308821377711265497288456544,51428099047097775171600239177707981671760948597163765976185185,51428099047097775171600239177707981671758882561827510506404194,51428099047097775171600239177707981680224757500039477286844771,51428099047097775171600239177707981671761538892974124681836901,51428099047097775171600239177707981671756964100443844713036134,421298987393824974205749159343783785855071735537063644022663035239,51428099080028696732792697971179160889643325999227800881379690,33797732176031713474923,37783489987423336544620,31436548934596890376557,379611415068972046080719214,3763488853160849721467804203375,51428221700609802007041217260626308309690496215621348814141809,3644649025913053013596536551794,4090307440055771812398194145651,51428246235524696148148382783588526237929011421568815883794804,20122259991862400286839628933937525,85080896313541645765783302704748050806,1897361958441785164376354816147735476363894968872379698917666499003879551732201849,291380788206617160766241146,29856974740725743986933940524136835,140913421747689606190331174419957954948,309522645737439278428797317,73112570400034631041100810131044088207,14848516578636869330168854129621392,64474454409116214706438865913404897681,5174360963117194438887455758878790776087787941,658861771935435996669724044141352255830468,421299992171395498041681651799051204490527047660023905206603266555,1897361962085907235481973706513684499738847765367077695658732697852712888078088701,15879132489627795101723336132688394354737428991]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1762572807070543369641238422331630783286962682605389776734957950775284593183514135712306240941329439835732761527148521680265231303914988052413960710157472809049410928783100620675110371717670355898765378875209615560992995351323533760516779187414078299443413896734352689666010171629615910049756583875058528381024549883473751930873046699153340870443348959130651738589199115880997591688595898369710504193348845485203941110751936580194189079030373504168916238888856176193033460157000869221724391782407186321461824933697958931343345690931290277595627151591703372668085358523809925546335882800321437938097828261768059229015145257674311715927582243027491260966678612890039677802935574916339094406402009549749077970210024070813820532619222142425737947893262798350075964951885167354642874792264650438156250664110152446903140204063830018394685987184503169720440481391647812247976114708254615095970825820622190168873866485302722222418741024715387692895433876582122257520891858198291603157174812045710704799209271971674052848148809823109928180174620061253220074045685384832725872029661950285086022489511225700740220640837580880007256907355356435805169268853569236523489296753436480042495004542564210114339087193593817094050722916607813693910850577082032835462066130669629079109738664550196120052523713766716524855097091687798767780226176984255751453736756098892529965075239793554594383888460749056033435670397400973409245052051857432589164326353071616214516451767452912118859025698072184906732783212067617154713080602247709553054469743791583364557070860890095797342532021214671753235264975153912972310035968902282310378468993678190156186022136390873930770458400795260406039832719295576695652758158304746954068189616176699239652434066114687737181420249015119459488346382522421419740528470515875958596281710102012667620287994713739511563168294610842986753077537031188176075523603233638916486479103208778538140640196821123848503607453068754910901177025835012393060647946220588135494247720210389228774072671571792880718914573239999679055757002934163658784254064857110188075064618256199811038655677956270554891868510024967764781969506063102599374341850187090002436591199431347860858253607354253719705507022178708314799294966537041949616316609200331374658791438506504205690802529146976986310275671380449710400521805635672567149029724833504212442320938013266469843759226439902941350340701764415070606040398026378271291886657162887890132144143217949040287228111783264174426751046663158569261306256927179238398431571489768014287031959890387874005832275420655068016148895897605544570003800013046039053193252037858012470139429619455525702444386210741286302254023178195545881245389135779868515350527817229511833639095110368248703472839469171777048117055661136112052070470845978884677406149783911845153364906253834384446783947953770955626492494942744975065876111894930046467774508218206776882900282276901821712097517068953766678645709519575145807677217131559070475613474231404631293849473589563849586439527511864054102597035219531328383396192048069089671478496992219118074214884356544978415385678004532971157268064470962830394838912980726347719890142103539418905632607736673046270476399379887541779390709763932765795781749962429158531419390577676583833207272641530867762267670205648909730781556172866664921457254927224620427631297385524613648674422670219743746031069264388310005104315587620496294106088005231019460021620957882592411309901611998773115016047173762151003151239981822988447113641512017388779205972970)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [10519576240831402278487878987345400002708682899363222960677,51428099080029426814589007466719509049149476738280460857031311,51428098933348371362869300154103150922611883950128736672594586,7870416797987819178001300456389275,24339961197672090489566135589190303,231611567192600728073285500018032955981305442659211792130546760102448965237409,188998373024882479123111825394445801487200095772398130516118813598247880169508149506751138,3783299521305122719464814525092,24340010744287881557513834848467621,104510035373382395821664052612957919237990045498029,28272963877831245168291480302368537117181709275604342538528642318277196465,51428098996206095372053428081774067914688095210479034599127734,51428099047097775171622018578662445098584061304088101498305209,309520579377813059704208059,51428098933348371362869308130039122244783520923703961344457404,6277844128170935127486617900535130572035273154828977486526,6277844115747814376471365651488976060477015259510607887039,2990990087325772395229620812481,421300193038651030415466094544312260060818332102385232747602655938,421299992171542180558813436578255938500897526237687377455584557767,2535592586705766442863904209608,51428099059071858264680067775750220065314314265316048870750922,421298987737038121557342551145785217408467545562520838685741464270,421298987001464208646132785293770374554651312901827816103141620434,212686865177129276496447943445840837332,421299992171503253095989641263961316229552912864639949052633332439,309522350283216752083876568,421298987663613038548206218107594025312997061538619274480535386842,1393956765138023519500501265801823294077661,3451281304730483958801831480027968723539762224877556257222284916210398,421299992245122911665091679416344244914408232170778145281486535391,84416119937478124540857959035077737186,51428221700609802007041217260626308309690496215621344787446727,156175039421836560740856597016755626019615709202271961946050305741297929206345176082168778,421298987491931634892942581985331300292226108696215870797773716427,51428221700619301946100720748559024789997818081332563706559437,6752763283526572750704283534578295943244191308142421971023837619428480922964774143003950208359904711703083994,421299992171551155639208625123352080462668544367654242257438948315,455856190476907422048289332868539705351984422809693306724752178140,3644650234838872595242509941726,3644650234838872560057064111072,421298987663466362243482209931635123910401986859629348708168940513,19437272542384564272078128566726393958494050629939994863603857721781992421,1372140806113260408981964200565262479506408,3451281297096620918412290513784187055012394427974740181512822633184233,3451281306939116439498971951417835389046558697837510725979441632033770,28272896471392401656013957804076741868613253417700382862113351563658312688,3451289535869273408434847246116909639221051370461881444437831793425403,3451281306939214525200628825658041369734930422933901667657525280816124,231611567853126003838513575569451402101370849996727267217812526993149285809150,157530394208510958271350639159535909887]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 89334382493417603091357097421216631353565633522783944498163868472605609628265923421508414171879129729796451336851563064935319555140239064592348740926608759689352850398904063866356487938194627447148778105150134692449541116771907206935153616978391109036226866930457238799911346947010622327774205131049532707072629603178435793488277807703857965821910992608517867966914892276545136041903961684355489139793766752515880523136898654653903141604890113175662230986439756798610048343491242943750124921990214728978311442410107564247572856413380350414310512680979281960410124224174137183538335332910593823758206363787668737083080594378055232274611265323549891343205385240268064565381004102178838715479221679601562023522240527223210861026857787263246016668838124410563475142605562121676336925470024572861359424812370562071592968850040502224554116001940208118963736551005116506810297323402043293679480322244403057408218592164813477123901971602588659791319690880114777936259805688101222771744069945348655852483474817817061729797473835194532786767776313062461749167162457679028626319048664325103053062518397430861192057307465498269532798828578381804625960108779358526730892114028444029366180179482429207093583695403281365375728160495039776748333910219920339816263443303064126022073116734242153203147648631676037361870996730886549514071110136548658018832114177388648448949291063276591066763811855742553376156225841683115772437067084798680156848728770362505603281201418901026095205272782091088935072348032046939543550019073170745162349730686348552584210099099817021731077246218140440712231234157744655611551399433358669284025532078629299632410162430900902435094882759599773479483754243223848352108634327541070015476551882397353733581988509666200278542925961656476874704589936665612536677965755720811381268026886176137455081541613210793822376080979624470180411413572340773564608497917977016932817942710562409776700207574303040850426404919200458524330768968318029090178609918143426246244926252329470182389392331843152584962200455869760414037413619344591956325694976688403340636837747054772155381436094266035015181131957446808273374065835327010444377278731637014356672660662107046674955766834451253757861064619729088502262846293606618170691993039444389363205587890008784414708438554702759401121571948919528341085806929305301844217050941600797459491765608046059693729032455171902313055006027742797838959619818505584890284636964870750056488303885376869775673679417986983836668916542745958956193775182499670624736161171773875371567911617240146787451458388109469453526200492121458381033463820379126858021872971661618843087449667304998967971718217310158608131303927588475128439862318345861115469240702220243557378318289732871538514237794998322337706977444970851784782620829655314076645790137055956907868545443757239898422268846166417186610474980928592280874105694271549190184833804879737403370510235417170628756983724179601846896260832927702780213003323134695093303768146543379848)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [421298986461989858204625355871050271831283610218908624618311826441,28272896471392401557928255781693238852737821958959790577104603235778214923,28272963877841691565153343152697565739599542932868899481022138788986403895,15543189163555104066571098653882249027486677645671517662179399140220874116213257157688,34805456739543846801808093971332154,71783180135056067456534819369097542716,231612230582627131222781442229032684708213424218973533441557245552468805205054,231611567192600728073285500018034026553210518775529968243683513966130690440255,307104349664727064778849346,307104350061043831988173891,28272977357814422318141032691184831568926685271815047209517876632288672836,299849024255924980822981704,51428099088993911322917791887913234546932071973745433120783433,3451281304730483958801830543374890984299126853555161542782304201391178,299840168900026480161602635,2535592586705766480247299554380,51428099080029426814610786867673972475971999149394437673499725,421298986461989858204625306864406854351699420018974945866123492431,37193104151229019241553,3451281306940023772651097525498778037749371969413151667570310080543833,4787213231199713579520076787792996,297423793991242603572083813,421298987393857905127131978511420685860543937052489728528894311527,421298986976920333287861677392069156059735793446153378966985948265,3451281306538583515698531136647531445495302137310299756285375969934442,2693845784153945568554172955756,231611567799271938118740730465274482618697563349694121462539690086844838362229,23204334446100956482164211436698743,6277844108074752363631507177833378576557451929140069317753,3451281298703657048373303708117866409004090763704104415676933262457980,6277844125612950428454960349244990715011620231672803278004,83083646369913287366921568327295614137,23042055352555133149195526585760955,28272963877839279956598477276174351432589844358919254401309489709471153343,2416734624242149627904492616897,85080734083962072817891212690069273794,4868362669401098509501331524861129,51428099056082721505689374416604714837515820080539102497127626,85080733776914257448889236381496032459,3451281305935785559730028816481368196825706809620022035407994543324368,28272896474681000854000527832310838368211997651466486898979825610061167839,217629966953473944232967393,11240523031189637519125851327807711754710760677,598938176717083698697919056341292748192999,25680714168521618996457,1897361958441785164376354816147723782923412520648847187157780758296011732037025002,3763492480381408793662777605356,421299992171551161486151827524702993912779210614116679546001341680,51428098933348371362869300153616333451436731133349059086793969,51428221709609729803381434215578410862144485499434190469250290,231611567731806243836335696493449744968688762708331229316575902037488228547829,33650680702579786300662,1241490982999838881994518056451613765582077,28272896385815518563636482160376816070696990847927123635362188886159572223,28272896466454080178750548313551849613587318094803786047911157635702766849,28272963881133504222524346999457766401852467589873562583577205499885436162,2387028893689268060276178304260,10385851615280202795499763614629126,1236237474771980884148270402580591660220813736856468751,421298986461989858204625306862413012427384174997571498475382553873,696973397761173752458366480077894745865490,1267801728500530117955602398483,28272896471389991837500688087426971057318302679574645872017070303029935381,3451281297096620918412656513717873055586133393139900405834265261948182,28272896385815518563636482160644425013744459210307782914785874676408040728,28272896398980358589319948326111959842830714018981763744790863740689890587,4248879824176412696225369832732,3451292826877186562369540401514312848019309609744190833764936090303838,28272896385815518563636482160376816071361604925058624418454961672416050532,231611567192600728073310061859999441950251308185784490748214221369427276774765,421298987638958406941925664202874747270081840023452578648219893147,3451281297096620918412291049072887775562627763941002069395570558942620,2287990063768978781201242537373,51428098933348371362869300153778632376197124578119051029429663,28272896466452674647436172138523551101838396290975386109255826933617180065,308311652621324353240776099,28272896466454080178750548313551849605610895405080713203318299531850726820,3451292826877186562369540401476189923431396154567791987611297635024324,28272990837777912392497048337912829187066442631851084027321255159781047769,2387028893541549979299991535066,28272990837785947107238271943144760731261700879268641980189995078895189500,164841716231478825134845020189146168831]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 9908729671516490133664022034768161782177789764025432620972493439619915485002950709167369053320466337451218849405286153928078329679497769046551373051920907746448688604652695215637908379303554208964075915734861130323642328650895684068969908121002860618572192964634377432148357724497922899916334741548755166512718665002408996428438828189236518580667679800689783609515125080943336180019638892564553221850453924083156118438217070681063470505882788894233037094996024851778104687422137382861187383060069711210931206028380630256748226842266739061599339763985265542237918405296729386313042565889318835996221636582917764156353782927952029256241502425962869623239456393167178529116201236240983609728041746006539315150497281589778534626979948467985152719027964265949373402890547712189782197719474866336614938549562959399096088479300212805057118902270781994883058410203087650870337411063916400197026578139256037326381739595056027673914257267162637032395059948109051567885285458590260115855379756937159429503160993142245413027256716644238393819253406747361389953725238275170338388386699221561924550313327540721577183740080244270868084392211630932867121990214092358574567511896505055626257765608828904079387353218375934063784099767483274793398973421496431672920347592551983906225435760302542805621552368771516992615497469863373681391509958110876784010682429914145202460659678841637045868343882238268874284167808279830696462291087122211887082208987191885846680172465852243210214495309453672691500861541921635222780770313309780732107502159116696658418366239715184481547198258534540974727394873786414357085888616090107731466369566551731286619528057461652897632126757956690002742901164073744195311004843940932305668824544119534062229943296020336491305166592178446385273118967467389790117642871118797260186352639023456445598407372901610198584514491971441373932725966674033424510516706104612642457387720620368494933056204098681635616678441381696752685415400868695178171366699937780955837895905299169159245372681717921366471321702653385563511917801705300548546320652782960916784852477776187777155267468097255332850527584024525840148348906839191579385510380128843087149640685063479655707649453044091588669581963716843083714959357527059356696658535017583696223607340424912055131027626936221662977624320602953790818993961624530040860261732766888839174573313212725497639181878261653803345822610829522296856398308259730927769747582146376822616910029335025916086525103254727250581112808250502527824599756351540916818054433860015800224240379177226166215020972242081114061662909223403414553164537386674416554100941329315859523917652934105990191012155861625939373444352737286670781301518346350808491212975040649012473454266970554384632793790320654782669830076091215528343635272014786166248339195356983835408935796085695522408653332129872000395271273568861684259360082695677963154623203238986678104008488787949125113387282565815721938247908357484659126956795513480364950730635075591066843343150727837723624148899806613550126899602886656884168413605666524995579948444277375155349862765327665920246706888397118365279007993646198967831816653606321627370560779643498)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [51428098933348371362869300153778632343556127448524063312363362,51428221700609802007041217261599992721278551969896607201017709,421298986878876540921277966043614373267184156042025643538182487918,421298987614564206158764508712687673000043242208794133185877163887,275657520292919820109496176,3451281306337593615614961181763614038730534878100780832178526518951793,28272896461518370956666071135889534472659187995832324741403709001064955762,3451281305935859104550213612878123515645244227470230083732828310126451,421298986461989858204625350423208276213479383355892352020424605556,51428098933348371362869305471583041490064256907415807977242485,421300393906047242552444317335425207354284489970052459941256413046,421300393906047258263765335495250055529844248907072822853623529335,421300393906047256802263698164347137326159416190789803197690986360,51428221700609802007041217260626308261333463431036181825896313,421299992171530205013237486630019630640591563386651336971819859834,421298987614555212808439193001580587755063537020340423604302692219,51428098933348371362869305472069948119515654824045322588569468,51428099056072490994228058096177289043686806099401510969327485,421298987271210362236708507567427781542981865132223758294057926526,299847992139194518105276287,51428098933348371362869305471583041529965745038561078127017856,28272963877839280863949579564635074070238641934691387073023855910609403777,3451292826878142950345846576535163035331810923321230928569553113759618,3451281306336931529649359874861126505597538568858689285059057657233283,3451281303725338436682648274508769677025644017084695296885703803060100,37488251812312495734661,421300193038791726622426568050528299345118064726135337896616312710,28272963877839882950695906211448263815715845706695408809012788701583818631,6277856101157188284677990393707434095560208336485935267720,28272896461518370784978678611667066655143750908101636723861587718333972361,1742414550712246196083825973650058978017162,421300394028673824219894709206681299845145851188169887864576720779,28272896440123597369502278096620862410055516829795316553393874283338317708,421299992220602987029831720678428028121312889686317797730023292813,3451281298904524303905677492560605688128200275269400718606413914357646,421298987418389797266898911753359205986749155621893305265105584015,28272896461518370785017591092850221268994877515385487333232161266957467536,421300394028673837738963271370151770715178361050765721293045022609,28272896440123396575779591824628945008849997542419252350560310329282051986,28272896461518370784978678611667066659132489689734399174679663617514586003,421298987565476444481138451574818741074637953427508822631791902612,231611567637495802066515892236026719226762742493467321622885507294202247954325,299840168900000091882536854,37193103907133142908823,3451281297096620918412291049111004052955758121467289313593848931205016,28272896471382559062407169831720221984649807258140010073516159058043649945,28272963877841690363664865761543051996294742060385414211930593771574443930,421298987614564207254890736710864861652806866746006397927826571163,28272896400625863097595310019056519912095193194949570685657777183774392220,28272896446699990702589079199395684250942902482744531288864285856443056030,3451281303725976032651880144425788427260906936296751516924914506317727,51428099056077240874549383530661451019393134019215392750092192,421299992171551151254703713130643325851614053154889045797025791906,3451281305131409225409264810285712784039840895983257062883199445548964,28272896440122391847183071494039183546794184067678223415714573840244719526,421300393905906562789250537293562541675996489421498132298462052263,28272896451636504374552697325860526451106926818574591438407896555666194344,3451281305131409225409264765640662255274012124890060145242174615633833,28272896451636504374552696960395914137587074804797801329095674793238118314,28272990837784541600419877717598475514212120324574600866481842188624773035,3451281297096620918412290826065436454870394196299546870823649792671660,3451281297096620918412290513827781086087995166743576839765654829449133,3451281297096620918412290915301088343901284238703678389765333983346607,231612120114245666590747826084757809080285162034936077077773373812637453696945,421298987467432661250010425641609564753783362189704838833756880818,3451281305131409231396306356814741370267814793483712009689106129797051,28272896474684013372422967009695396082104168283703166033586378076761014209,231611567893600480238461348561816330250568166832728938031607209167673451528132,8544958626930471799833676974725516587186682712189927139485662121365676447203109678013041884446663,3451281306337421994073316321733612962182337039925384811748907576901576,3451281303725338436682648274508771006497107949033679968961612166905801,28272896474681000854000527832310838368212727847914316378505054135434264528,51428098933348371362869300153616066043090061475448760222793682,797434986351204641201859256249113403533263058701703489753024844899549529964250896423939035456324751671255,97343137982324785302961334991346851017244628469347873725380402351153994757336556598078054491801698269,1897361958441785164376354816147735476899221775899409114259558857013630047550881781,11882470973077765626557617607374027601988670813035217712287952051188616483361717349919456796098554,3712353632041094703376003932004325959014585222679346129607534418361009570075166581235443801393924415623974019314989219839]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4531240328398609044175711639554415118690598324022839553732341953560920676774814111273717631874119471840379448488705844941484364443405225329345580799570297186842713869342652457010030956392363053889590704579708813724608351964379243134508492968043397568460042782006431527162130841089483280912488044606081600012709073431096929870619343189311498227325358202343709604790640708591438042692765586000375542733027930997058456923328402217292785338892543982733395447072474404056288817341759377638637823854730981084061885462620824751678881624453282446873309512404983414843225178703755054279182085373944211493270322677410534280124070002819757949481901340029954916820407467485262708470906728708853326343359108704880963087950884207205120063307723405108954637838661957896033060184937610666576912674218575057276083387058853589087154045729495332885650716666065738758828359079525940711961946306592528413987474240339403091655031273737028501415177179613879023112439188401392483490000780629975276606102706161178266856701264615196714855719391130441986362230822829935324907899979054714633309059420767514078622643911005007300810535625959271380934234070877961696154556420783396500759986388210295377573271041840765784400114944350398141757839469940544407377016997025861038767733392026192306784128924586287411995153403398228116861199655642485972275247950445871903692792400850475900942121592055834768658924984116551445451001623528858186503062349511964858652894566877819338882365843315635075253926683346440703096951183782917485330834680685537232692264544050315061881539671231120867367408677023703519933937075585524311457398925973882305971706129072929181873650060685678366464034886369466629613955013376110323999119358320685775303200083531401577195456256589363242738656031954663944234215290768315167242574656685070143388614296803850022981326429835011734792551020803899028687666088311346486334431052799192311502363515206194228836567847324711788996396019744895825674111070552858134171817582920021286290371404828760006158000742556369634159951894882508604288612193858761628200315621912608807268380728125664656172316234017917775513238871149292507831706349874766042596318355267516869131198198785465044846383368256207198908577586837804119747982647661163584588240320526372191718667489645128469853503335295771514381073984519689356998791851048025405639166567715649041468918270308890573698672875277313235001901872228052622216724522499511998213925662829088289313042741106747978529262605179303724804274805546922561088609676362385300586096223581927542391101665624724490799480402899822292581151867704677670749009485331915576467639339196136925722602093912137608953967468163665730487776486573138877002709990359851551285425389359509083548069751637213016631704013167118391521429061821592538067036793167147574316711811017291279681475794470055218731081534683996172610446386230561418330097490379145597793781989710196113521144838811608082190624861743003269762832494744960256903177688937464146523196848132291028960452996558374604397046279341710779256817102821544062057867236834187434429409007560781279159237680750355897739276627408510718463355270741940460576812443595856355881093562003068706550069)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28272896385815518563633483888920180155325260399273173723097930516044628014,28272896385815518563633483888920180147348269356372003110994284587896455289,28272950397857911592971582968370306415657187331004439683151940644122837155,421298987344719263095675003406048378457953328918952980035557834917,3109858921414632362676747092134,33832327020620519869034866661998759,51428197180681148152819483527073893716619890160338305203224744,377257188614882644388613443294714384530110764621656427875312779600312650055853,257528946796050270114726062,252571818975337407740027598600206729392,421298986461989858204625372201280246040359834463995174700318638257,3451292827882896123672091623193093391022323270857949072138346917970101,493260330450386190789722294,3451289535868979274064957517116705160865530750010593534798100136116411,51428246235524695479126026827669831991857463242117970704384188,3451281304528807458812143456957473010673034166472483951290622787109057,28272896474675175213185529604771062148450348587611634603978428720245293250,212686865038479994162790933477553127619,5298050819081562709510273089906215848641062696710042049382204708929733,9168718792378057743943612610035910,6277862087468073225251825072531584800195967139339226235079,421298987344719263095675003398071955481002774352743559513320112328,252573765967734907573203953158552305869,3451281301114064114761789076753081273725465043567567224623273784295631,28272990837784541036449545326653661514430902639386725739628420281043697875,231612340943130960170594675315946795126217954421856057259036018942313864544488,1897368297005683980015083557234041068009160917620205398262807563830965975241998578,3451292826877186562369540401476188593229824895591381239297230133707061,28272990837777912318931274968892936961718466604346952993411438278016418113,6277844108074752363631506366408177329894035245240704483719,1307904426612367910796855482398993382754535016393630868865148023905593464690971746724299194794,421298986461989858204625339534172534822676715042169251797385789874,421298986461989858204625306865071468418906848748851227757216973242,70000501402086946339313609346572961871538650865006328985778798000925826161056030403022271448607539683,70000501402086946339313609346572961871538249056857653679522319734420109368203458854263273866899931638,824296065422491531747071716316348242300988176557470750557837665092931566367499312201608675259049871065599]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 27617998391362053232464599889570282147696612211874688274632300560911491764029580407651182972816027544484644242388492967787078952931404694449553967044997771255328691696143512124471230250569251399704483609087926316592943577737799627795583087036643694411732108081486110663164781418946925545684576125178394529967019568215247536737254604581033061418422108071937410713014830483849364100896869771111221388484167090497022951194648545492215625219890319450158431049520600907904498824136530409469500395312200946410290654351320655746515250538696101414466033264114343286476731271501864560906196550220094089489688829553868311024413040722619082192023560859439744325856861105608210980537927694122210451046000883991510327132432291518540043568477548262968424665199783254508366783111128965033182123152287889198718986918827126440848106822827478425195990083835961799743959656990582529438393919064700522912575701199018968629788975131537278408461266184320783148187476948521184379580844845909225261156179307226831348476583772503492596653299829153325665937015793714704255326119375008851040683416888829411753719091724253169078495433316570442319101378004586304804618942615628680517307654267385032489063730729460419889276918566885854024166589377232639293333673908043280381873337806917959266806591492173333807999212442094377944231231484329219081733155084986553495162709403281996036049103471422393717655915958056780106953757211466138030203760772673101347497095363971217099320468568233811729914623185888799737590675360357008522383965037190927079974667844346894768183714427715496536210181110427026193752510033793643941962304026799954126744463994306975989159565155445163855943962781890604008239070626432530936654813702263581733776024870918356062124634035768429939450056424319438181456670937917673076946291020384011558174567467292547770923382561806588264875238182649225186288595864987655075543280404568320574850658312713628008093282532511463953824285415073646234019195512651359995817953494995134130564587538524866452137620759266161593818194436122299583834665091988519974024464289092648308117508145682876547844636161312901101050610186314919168189774626900104379411940686691901580718857835789799572155891331593522674899670602230893358593115105642018229139752581918689057636522719223436103929662446856889889870086211947388754922383647640157074397716664263812946431311325659943946183152424766752251424521202840443867954264684309209179137813194795933573636101787594293543762097820145844737069535318068001983533472669157160737089174782720991381488284403256887716828993622339878211813872614999880989612805261333203808605575585059333518778286365603855090177914101749286481896284398574117872674344765159763984750176812319730618432218411785965434642603068737224792587110061201323243318747283523075292747949955009020271671679868296532771677043896467285251175279711860671640181117101301837931868436628764656166587207242465176189881984363833874990888)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [421300394028673824219894709206681299845145857238701944041309651590,1043088257719471951445605306086809443725402314165394213967228665666752087230255778870074458823,28272896446699990702589078833707999143246872598888890692071629852699968276,22068054008985422447789486073201429,336095398351193232072327958,473912941787260957988832023,78202758369601701674500608952328847152192296639863286720195638533118805609336927259201675098136691484,766338392098968794388611616993180986741006814449419037,3451281297096620918412290736862451005853361852530420196253982434181925,296213834991799473751573407,3451281297096620918412290781463946722423145834700266448181557113832352,3451281305935859155433854618190839515256699135355823228893742259684260,51428099041103425670858765063241205499427827776956528516318117,295011698492808666714129318,28272963877839280863946586409281820381062160788153984125399600560761389991,28272896420371917785449782524916177325372590670536607252246917155059057576,231611567192600728073285500018032153040134779640264311401850512363217756505001,2104868625544651768746899509017929446275417059143012720450904075263446160511648688,34978377817952538248113,1551770677049466005309403061826573405307828,51428246220538455995078313216081938493791700004211660453495733,6277844117574691423134994299124724141417743584921260049336,6277844108074752363631506772185186505147356928681484141497,51428099029130804257844008357316668909733996878378067467092922,51428098933348371362869300154022021291452603073551798832645051,421298987001440261941715899125802221676693753192469774363742094268,6277844108074752363631506366408234160918433525596853027773,421298987246639548480258116470449554722369750556868322799945434046,6277844108074752363631506366408243820814114049839944614847,28272977357811208049685765763492557730799861958313315361649473333597488064,6277844119766943879131348676430251377210404290538735846337,28272896440123999275697740751468105374360686319722702923394304600360010690,231612230582627131222781442229032863125066043183346250459891427093005051282371,15543218856989429599574043175354775329031965809670324389095747454650269794829681378245,3451281303725338436682648274508769677025396335981728546879843146318790,421298987271159477134112338196871298465044431251218826243202794440,6277844108074752363631506772185186493636552597889704969161,766338392098968794388611616993180986741006808275403728,421298987271159477134112338204183107156831517893769791656287978453,421298986461989858204625372201279758995085928909158167095676945368,421299992171395498041681651807027140372713897737393006194631558105,421300393905906562789250537296886098572051955791001978081148584925,3451281304528807458812143456957476999411904940589169873663348102317029,231611567623966457167733134320529892857685452296779164092715131766295392863211,1043088755042411900008673232159382295814497068042848636569197577717119615622044844541827007487]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 77422071178014550933785395270323933635058271630265977964184156113205102807501413264652038828079118293465164396598398531350740630608418059420071639905009819424486803218564563013105983342504202366177215465987308802219015373575174116929942395535286243787750735577779601027535888133227786247357701634167666752389765814698299955892855794446040755265553035618366318317083272962893338012639661142645017953709367780970476844685787635163884536096847202294825194472663187986793016990381603018317901376672399505640378326747986480810398772860078049343866362985037444683359303540824906303524527083278689593024172238285963489443346051010640468172155535158069655958806385105504812334909659623842518699507856017752851673002137368775107563835245073045056850762608066732950672448981263900555715208659277086019891131474453888324379782028296625658057626187200345964152639831783562764667521661515653187482798592364732028169244132887031728405198239692275930264601056906156135680118634690539356436247751639972595483357612368136445749786322192820914079414054963312970442596018781611124735062408527950480105818567595925042862816762867744597201765548730929785103837302717949298078283662360493062791618685819469163630917608027538111472197981881155496598025323484719208133277484776220427337902208817700274861476221595340931609760247435582205538445999211160638766008852143800067670389399264738801713046884830587021299602995557274700504813586947484673769246088944581852673073889544821484155755255202276512673752541665441419801581223857754348873085026887928934072770977581537874276662304812788381260260853244635134797096978613853990612920824813192784593177338633507764640308414150431673318843023688785173619850134147051272810155879837069133060978344296895406239311610162355845607961623199151583884145968857003900796991194219694454823173705392832330787805682255244712018268059135954146986027356480610816745535294910416358114837106121774521514720500280588046196732178073945047107448626731602974564430314131281935824183747952170284182155596608488531916648229833843392851365010188530355153182454448881502048467414108368695613240075944837086328350892350140735580514145067253955245711520051257568415382289094844314196730742303174737512260466187682211809577442751370049379687768424648411310492251082769416990656715022538048383165505316062138856909435138344402609987124800242622264319213685715714789181433474034763805936960595387722550896278793431611330017292878997079794342033172622779963875788760751605683383026276528079241088844539202018137318952080599455094363815068078433696335832432118458702106225917226631955978956861337265998754903338925990631871657844507208837038163149796749570754988442017021378499913905554358962245761337438139248773787734753020407733261381610849826018855351779153770253759049580804309424495650625149920757625232979304676549954742778214862338888754468741848286776731170589081743349143808713788575663641827451038891645811098670138677489716323023135662030207517593589620881221404956557776)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277844108074752363631507259022453832627261730455737517302,299836037099438003320276236,3451281305131801556241078730869856136998969796748854396422992100771131,299846662568207819967612221,3451281304327940203279769627837005461572281959704787073454318352614721,28272896422017422342770988567071113840822879103941510816623777980082996553,51428098999199250725307116592992060601610000795455747726951897,51428197180681148152819483527073873904752265287088977377936859,231611567192600728073310061859999397348762240677052522069019139508184837703134,1897367392379986813482306835147561920916763980999916198499992511028896715531798015]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 937244638383939228005549215146642334833993143988461654126212591560673571337524665793427046200430599755647543446058980191274203784593993916757912230504992083050821983592345509430952652401070748524323681183581670868400824958375935774246818483868977227153632749309134978495157639950027584476920519506334754351413550730038003794793698845530195075153185569290103016235652385958362707607413852178216326558484924838957522310476656356167539060794815135688795154974589867539905715790855095741114738394538205646600266948265082394410629715730261986489679774638958425889329675864185783184332693559092879635517216309063995040951588139777884649884701463558627485462006910476637123486682776525485391478030843612620441280182465049933392644393482562565647742653571877701346789717176293795712557439397867772620196359750577736776333636146155852981723492966600810928204436141403554449182599630509784236413075696500663747668007320430677442688568933238089589989573985635484871035806226629791260666415277565720404233295096312557552789125620771786169177315301752270300637895863555163247100954322038590310928305699195922165586281032621549593519243961820912963065750856550936108584686886613086141640049021760014575413210461306487177064551542760456290691380461658641715989583288079896897038466162779277798979441768583451316197559312182332402962452050698794842485633536987189557097040318188997353605601338378406147593611907081300597009578084369686587587821354168400470056486039867223557759877665647497233199386532710427468249392474567187181306119974458304330112038237616958541620414507265398612534209922784019213737309364964557095359853946579946279754907998306343259886581828679676485556771732025409873507900767243683850180996339310720905556845264101736228296692674155772227661020455306181118195722005441500072110183610435673382774146870637960991584265601021961469048969041866084547665444518052624851309353812067417870614654497431772865812276872625591173402534354187521999245980334317943269029031288444141418939298374168863543799698696511072028497535983100171907221524141515412168239966458812961455061291180950221096833494674556747064726423971213546612309783360268264523965552580439245930353555643883874851409518347122713418295352231287034260113960994028289305708262232616438343657559398139342379364403201243884535947730567844732144118079464825261506021007960844269850583120818633746315895596233109129262433187305881462451177563838475271430129355271668567986697196166197988605478863193198258401715569387179743998930473892341928224354516872017318991267802214041453184171832770651097477521937012663231434035759075863955719963151645151348721281413030597627032388275711283585455463102734818446588319033981817608897980457463392208971035555361732751583860829820719078828770950275063242605580464070570616792782985756522119750680037)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [766338392098968794388611676430032337432026639609284154,231611567192600728073310061859999129712590619651161691657213400538074846250561,766338392098968794388611616993180986741006809080710722,3451281297096620918412290513784201679116565815959103528983097563334218,1165311908268953884758064284210336909960523029556935921282811546472333842821174280539313686094,3451289535868071919957456091537823479177713321660445514545473516389998,20122418460279491042861101187122800,766338392098968794388611616993180986813068807607600753,516739859097792045608023192623161674630564122545598246330605323892,421298986461989858204625306863077626425229474939495517166796457590,3451281307541816291797750178986272501010166092144692843616206039467640,231611567758808974425494755618326074367337374523359791615200534833154441004665,28272896385815518563633483888920180155322339256866864641546027520024659579,6277844128170578293784040456101439174331150852326155011708,51428172660762359613066586007183706901321123471634330668680829,421298987614555212808439193001580100848451017519982261405521725054,421298987271252276276968528052112179861915486446672437980498413183,421298987271252274815466890721209261658230653730389418324565870208,421298987614567185429852207758286025434600629310479282804913784449,3451284599355724182157559333541213723309359833710893620980105878619778,51428098933349467578316621984596156211864532747074472418133635,421299791304139965667897209053789174720708134617813217608979105415,51428098933348371362869300153616095695621679503306836132415113,421299992171395498041681651807027140372713904673476868702016030348,6277844121593820925794977324184857431092373983795721717561,28272896385815518563633483888920163819111569134465420360646370502921602938,3451284599355724134256112240785352508760095038689408564894433796867979,28272896385815518563633487908852732888293717992339846891645709223774308351]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 2925018219572948870859477288616862014769201372300180480032204418930038797224713983536453610249984386925280384883344559764520563970374846765835293740527088235241063405636289011842386457302798016105288858318915372537763511063495803189074217446941106597248253829317337796312268583631166541973564606325787547248260335562487654540396755869277443329240354445086925000339339441330887675374823232385908136014791261761397674048299874519374527399860206558125415704413875597146912377634926582197517850580007803899126660124733544066517955849599489401709374130292981972077484709555424134443266410607884922104528889417330910107666862335315095587472326409643456066901873814481898463815897090535273093192070047540221243117496411787366205378781433175601316374147743350789950763801599048755283850959068206963158538060500417315532311309026081042492306486473896938132140094282668519334823598974654237985229663669481042689784020290858869559444297436939740575817864659529499759307413001901735028128595826440599708991569865811078230483885446408012446272571315099039340936455460565170759281491008659701574382131432482842904652087037225280142119368689854495327500428913082162169032189727785694044886994255727111589621703916983369396972104098461637368408430699240609931037083670615272409636166067901967982032637443350906964398887634669657486877594753821940110223909502500347431602538859677643163191628501472650334111899910810468343968498022901895978079424897289231440166327491537813508028357013127317156610143535220482893982990095865095597201974537112434194832188876764657685301547287396530836106908591731919588661474434835045438673596072794229335537509822726631183002988033508153747102074460263952964928712186778871063360594835377074347120832466441043316056194322233919506027534807615638660745000072635058119529501758480423286040402118021068274392852038198459836690697819952225943525750999204842000822905239732023955933131720355179045137992320106005336307165642246541413786405103167040581284348642560767642970518566123161634932281034862872607543680854657310728432154343876928212221946683582778422187781077299607798114810438748400652952864868894482292964125871972127106435700166992692778490385693030013442768905894274165276829709570774206459490308769510894956915637877964136157913542843608861674147090358092481437328202086605537705610034714848029181981151749961457515090972480271454628643117039517623865420690943201582330767344076274111118223303188458316456688257765098984592321658473998218683323852842199621498716672229520620050673641581698600531807137885642659424375482596436309693338816324001272088409892603180122094686582598495874561951410504463213666173950625116331698758973462803887380261052612615562274979364697713674166406415631123575211099215307819126843773824026732153462285385976096335622040435872265402469130098639786364940534966304638598005540021832663546823339014710928821926990140589596468662071482364825595887165120568020022670461549750995017572)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3451281303726098566444270053096640656134000941534336247706510888454215,3451281297096620918412290513784201679116496491316755937684321184008411,51428098933348371362869300153616343283629536579326627290040831]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 764407394280872847306925921935679095639261811999571557731003116601621746305922999977347070396761943071559575105701943757506266750924019238231400770570171268935106306192871958402207953178402858308652443099396196313114166936683782600281660461109966351384953035401713306387384116193251268448981475774265253857617622520650456837883543164966739945589921878025287904724683214444487195925330190418513865629065183391493074814589822603622723145072841492740885513473777572093605181075852971943077897576763929851408562830410389569276881724497369012902312181527136525801999803499908083157407204838926454103087334450835336725838566363305903044906628766797825780422402378585397858058731915142526991535325601703558399744615151879478973584372706198941241293463072717837330417766197526258217048810442724109821000414075501302160714931517365290108400508447102094907982064306328547612992924188362224312881957053562278230074904142925176161476033000097578205181298956598530746980680913781107923286461697231482022674649616792144546016159641032458386785963787001755362589298930019980187403417827886559627871885173346040271148898735826307682151856865828276137986061180888667893196230974139314438348513527663830353134304903108904481163810811081401770385054890294092104695972013597189843903126423190719646626304937261721715824587740049939320402410029974877443341000018768786944925529162774108311464309394933533823183466488943509184719470677869632849865620136799430021889604066017739050044121726525577411483423414699606678710097821184563745049983477686759918398542732082822324087243269197431854574091622274213403799218343957377500029343241721000945732679847705501722585524697666258829804587449282244660483816138647795904339905576180349190192850545558757088743859942500005854149473105510526980040282629917194207361195778197870627997238693724359720327079232605353018269483500866286058170006981960603479015824942125893522443747348462736104161165384300670728639337273368009436715013459657709981740268046435173294189538760332387045186826475002403721801480077506776264985419367918298421612807805838195080215486595337445999786682880715671707277241887477303556764240087555453472811297551998465821568547364020333607930062856667837396722051520270827998906010277377065924323046174244348881479600877899148245795818373528643221702873511279281539231345681003106488698921078420228323108781939509168039349412407063944541965636896307307679140724338069273503176034313063688863918564156505808596583120764675497724943406562952036293307503925073114657859196374580609240592073881791603502510074999981407035136618454638092115816767492503531759945276815724296409437070473409728438078705859475701165003866095415300173447764878567681372346989848839304948886244170252144676699127489435440906530800504316643919798205)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766338392098968794388611616993193973356925496150903297,51428099029130804257844008357316619354651150262583287117433678,421298986461989858204625306858423056532789957710025309349720542031,686226828501876267949985018426568776673569018805837327590264589139,5122811165745083550844937491840588251047590248379028565512134453021538,2327216579627482572719650527176163911964011119579655850448012305254995121465641848,766338393347832304907280976346016423888442537949449105,766338392098968794388611616993189693712300395534928787,6277844120132319288464074405981172592325558907963056245754,15543189196122070903297359206127008141568991108122110869142433236179747630722816330751]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 9163413210885869507491769438318015327215800271723941004421968645057333878435719017169448525392495469779603004829925744878437421911420794048622470422754683049601461706083054420422792013626903059595296307066856666639622327901641919117339296109560973377611754049671034808929517100373796791399424135212501102949157055380247700091881939538636767583808130406578088663413849256724163626777829393125202030520104873051478639918724184383580498222912759008141486827923433513854278672794396292670864860827034229321291881518436000397714252598638818829815472280464123014855316627626238148727929059760806651109981912422169062403959628119873120824010626986965113216717563831957881855863686277133800830484597100453322847088659392290959340676071277182577576622458827511236630738029036434133689657225163016538517949947722195240399729427909112993291329347867030870366856453054186887220804175876020709149005535215657973541603981952614983565109374435984100943539139058246104666618851694487866646281636998632812381605670597668144453816288639040426762524098667841782718773850091186848115826358751953595308108238870876343441566811994078972530805968464870146900219024186101229756845242992101084775184045161914866217970143277289605102697149707996446035071427475751670229306714222136554037794213880042873851711299535390978891856255165953023518491129417657475750089942550080477488752534471952483991215605168770736272085585539041541361015625745737754342957200003378964243328087913499459417598218537122219567092581632104204280415273759950395727431510103807828965872322189627538222644631123937138099179070372614038220572121574376557144834967375512871521662013486711455325045399730941388702418751709778248555329188484248842621288076671393780578185639263682190732698679845109870789316636688505986947740378284776655599824390379569012159470445634547719705420826475141079119710287557781792017236259977190916765913982175137850201989308363781470786491469314677902655505140937378965780094455714621792483926244966758927751006901295741781520838088983234942623461102200249417846285705018625383396296212627915464028841070696356070644303657714513015315610764318580359837081415508482359173506516441709919628302879366067897997761752446919228757344326649754805594828447944121880005930238529090510451031230771152107153113568075659844267068003235643823054002640871493400475336009604476765477480736118789178196518075597536837713050151937226614204889506666119959624586993886188009412571885675738014254843398105386177433098931226612712274031779961085926891256359855655760642470611347919362035378988168655555466535089802357557566613179307530051265956637259577431172384983122429024906710557547255215264874479291485984967294930105471926007163750556976065304935902488218201032590066548941002904512941092511596882937503842468814908392733695543437565408)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [93547167004268651658766066527487913420533057637402]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 27 s30 19456 (Replay.Compact.unpack 27 19456 28799662843319060034268090199142755470584587032117614548865293203434812970824393515443059490616038433796688619663003000576277528092856911862208)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116244402085899461818724070190048969468454623344028054973885304888638589370368 := by
  have h := step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))) 19482
  rw [show get s31 19482 = 116244402085899461818724070190048969468454623344028054973885304888638589370368 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have bit10 : assign z 84 = true := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (116244402085899461818724070190048969468454623344028054973885304888638589370368 : Nat).testBit i → i=29 ∨ i=57 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=248 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116244402085899461818724070190048969468454623344028054973885304888638589370368 : Nat) < 2^k := lt_of_lt_of_le (show (116244402085899461818724070190048969468454623344028054973885304888638589370368 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116244402085899461818724070190048969468454623344028054973885304888638589370368 : Nat).testBit i.val → i.val=29 ∨ i.val=57 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=248 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
