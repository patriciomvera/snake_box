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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545744547843) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 1105927)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (.fork (leaf 109412615250051) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 24740957888517)) (.fork (leaf 42334217805837) (leaf 95117487743109))) (.fork (.fork (leaf 7526974222789667537028) (leaf 1171471)) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 18143082831885)) (.fork (leaf 82209907429036952849072140) (leaf 114908697043081)))) (.fork (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850312))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 83023128322179) (leaf 85222151577731))))) (.fork (.fork (.fork (.fork (leaf 98416291111043) (leaf 98416425328771)) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 46732801122323) (leaf 29139004497941)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46730922074117)) (.fork (leaf 46732801155093) (leaf 29139004465157))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 46732801122309) (leaf 83418980840614172431630340))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))) (.fork (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 31338296188951) (leaf 48932092846103)))) (.fork (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 32437673631771) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 50031738707987) (leaf 120407194820755)))) (.fork (.fork (.fork (leaf 18143888236565) (leaf 18143888236557)) (.fork (leaf 15944730714125) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 86440483642843358226989070))))) (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 105014166282395))) (.fork (.fork (leaf 122608365609119) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (.fork (leaf 18144022470681) (leaf 35736342749213)) (.fork (leaf 53328528793629) (leaf 35736342749209))) (.fork (.fork (leaf 53328528793625) (leaf 35736342749201)) (.fork (leaf 53328528793617) (leaf 53330676293663))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342732825) (leaf 53328528777241)) (.fork (leaf 35736342732817) (leaf 53330676293661))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863905425) (leaf 23641983311875))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019452690563) (leaf 98417767637123))))) (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528894275619) (leaf 55528894341157))) (.fork (.fork (leaf 55528357404677) (leaf 55528894275589)) (.fork (leaf 95119098552483) (leaf 99517145063587)))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 99517413531813)) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (leaf 99517413499013))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 8412526040113556504708)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005338443943)))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127005338427555)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 1384489) (leaf 97318121824421)) (.fork (leaf 92919941079177) (leaf 128104447402149))))) (.fork (.fork (.fork (.fork (leaf 97318121824393) (leaf 128104984289447)) (.fork (leaf 128104447402121) (leaf 128104984289445))) (.fork (.fork (leaf 128104447385737) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)))) (.fork (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875))) (.fork (.fork (leaf 32438747504683) (leaf 58827026571307)) (.fork (leaf 32438613270563) (leaf 58827831877675))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 96218878664867))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 59926672416811)) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189))))) (.fork (.fork (.fork (.fork (leaf 97318390243469) (leaf 130304007577765)) (.fork (leaf 130304007577741) (leaf 130303739076749))) (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349391))) (.fork (.fork (leaf 61026184060971) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015240155307))) (.fork (.fork (leaf 131404458762415) (leaf 131403384971431)) (.fork (leaf 131404458746023) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 26941189365777) (leaf 62125695688749))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605713))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446929)) (.fork (leaf 97318524526761) (leaf 97318524493969)))) (.fork (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225878437923))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133602810945699) (leaf 133602810945683))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 1482805) (leaf 31339638464533)))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 99517816152213)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 100617327796375) (leaf 105015642742935))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 35737953542169))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 94902964506261946789871642)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562))) (.fork (.fork (leaf 94905178124557991190806554) (leaf 35738222026805)) (.fork (leaf 35738222026797) (leaf 35738222026781))))) (.fork (.fork (.fork (.fork (leaf 68723839311931) (leaf 33539064504365)) (.fork (leaf 33539064504349) (leaf 68723570860085))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221977645)))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (.fork (leaf 68723839311901) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638576082975)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 69823216607263) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 9371810785588751483038) (leaf 35738222010417))))) (.fork (.fork (.fork (.fork (leaf 35737953509409) (leaf 70922862534705)) (.fork (leaf 96718788228421268288176160) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 125907571875973) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13893181639) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063)))) (.fork (.fork (.fork (leaf 14430036103) (leaf 69521130762156212991049862)) (.fork (leaf 44535120453701) (leaf 57729259987013))) (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 119310502125765) (leaf 110514274869385))))) (.fork (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74))) (.fork (.fork (leaf 202) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 130305886871749) (leaf 130306960629963)))) (.fork (.fork (.fork (leaf 121509793849485) (leaf 1695823)) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))))) (.fork (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (leaf 53331750395977))) (.fork (.fork (leaf 62128917192781) (leaf 62127843418129)) (.fork (leaf 62128917192777) (leaf 62127843385361)))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 63227757764691) (leaf 63228026200147))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 121510599237829) (leaf 9003002018649834406084)) (.fork (leaf 9003002018649834406036) (leaf 52232775721031))))) (.fork (.fork (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 53332287348821) (leaf 53332287332425)) (.fork (leaf 53332287332377) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136904298930391) (leaf 123709622509721))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 136904298930389)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329)))) (.fork (.fork (.fork (leaf 136903761928345) (leaf 8265118743802991411352)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 52232909840411)) (.fork (leaf 122610379350219) (leaf 121510733439179))))) (.fork (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (leaf 51133398294557))) (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301)))) (.fork (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 139103322218715) (leaf 139103053766869))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 53332690001951)) (.fork (leaf 69825498701855) (leaf 69825364418591)))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982)) (.fork (leaf 140202833862875) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 122610245099679))))) (.fork (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 8265145767599913156766) (leaf 9371954918371161129118))) (.fork (.fork (leaf 1843297) (leaf 53332690051153)) (.fork (leaf 53332690018385) (leaf 53332690018337)))) (.fork (.fork (.fork (leaf 53332689952801) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212121)) (.fork (leaf 1859683) (leaf 63229100073059))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606166782115))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 55531981545509) (leaf 57731139018789)))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (leaf 65428391780423))) (.fork (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599)))) (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 136904835916005))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))))) (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 131407411962059))) (.fork (.fork (leaf 131407411765419) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667)))) (.fork (.fork (.fork (leaf 62129722712109) (leaf 59930565189677)) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639725) (leaf 132507057823917)) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590573)) (.fork (leaf 139104127393965) (leaf 9298240007368016167084))) (.fork (.fork (leaf 8855504637150434525356) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574823) (leaf 62129856897071))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))) (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946257))) (.fork (.fork (leaf 62129856913489) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107241) (leaf 132507057856721))) (.fork (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896)) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251)))) (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315699) (leaf 16309313715)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 69826975260775) (leaf 69826975260759))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 136905775456473) (leaf 136905641238745))) (.fork (.fork (leaf 136904835801273) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))) (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219)))) (.fork (.fork (.fork (leaf 69827243696187) (leaf 67627683504187)) (.fork (leaf 67627683373115) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419804)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204310388927)) (.fork (leaf 140203773386943) (leaf 9445881521099734106334))) (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)))) (.fork (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023841345))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889525345))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3293443) (leaf 3326211))) (.fork (.fork (leaf 3350935) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3211535))) (.fork (.fork (leaf 3244303) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3277077)))) (.fork (.fork (.fork (leaf 3277079) (leaf 3391773)) (.fork (leaf 3440925) (leaf 3490077))) (.fork (.fork (leaf 3522845) (leaf 3359007)) (.fork (leaf 3408159) (leaf 3490079))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3522847) (leaf 3359011)) (.fork (leaf 3309863) (leaf 3326247))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3457325) (leaf 3522861)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3522863) (leaf 3391797))) (.fork (.fork (leaf 3424565) (leaf 3473717)) (.fork (leaf 3506485) (leaf 3309881))))) (.fork (.fork (.fork (.fork (leaf 3326265) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3473723) (leaf 3506491)) (.fork (leaf 3522875) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3375425) (leaf 3408193)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3211591))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3342667)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (.fork (leaf 3490133) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3342687))) (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))) (.fork (.fork (leaf 3359079) (leaf 3457387)) (.fork (leaf 3211631) (leaf 3244399)))) (.fork (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3506545) (leaf 3539313))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3473791)) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 1105931) (leaf 1138823))) (.fork (.fork (leaf 9663807495) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279)))) (.fork (.fork (.fork (leaf 10604306462) (leaf 11543085063)) (.fork (leaf 11543830572) (leaf 11677319175))) (.fork (.fork (leaf 11678048302) (leaf 12080021511)) (.fork (leaf 12080701492) (leaf 1695751))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14228185172) (leaf 15033171975))) (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11543085067))) (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515)))) (.fork (.fork (.fork (leaf 12080734260) (leaf 1695755)) (.fork (leaf 1138767) (leaf 1695883))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 94567664025616) (leaf 95667175669776))) (.fork (.fork (leaf 98965710602256) (leaf 13892714512)) (.fork (leaf 123154966773776) (leaf 125353990062096))))) (.fork (.fork (.fork (.fork (leaf 131951059927056) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 10201194520)))) (.fork (.fork (.fork (leaf 13892780056) (leaf 116558433779736)) (.fork (leaf 123155503644696) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 94568603549726))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 10603847710) (leaf 13892829214))) (.fork (.fork (leaf 116558836432926) (leaf 123155906297886)) (.fork (leaf 125354929586206) (leaf 131951999451166)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (leaf 123156845821996))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 131952938975276)) (.fork (leaf 138550008840236) (leaf 139649520484396))) (.fork (.fork (leaf 98967723868206) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 12080242740)) (.fork (leaf 13893009460) (leaf 116560312827956))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 131953475846196) (leaf 138550545711156))) (.fork (.fork (leaf 139650057355316) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))))) (.fork (.fork (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.upC 7 0 [6, 5, 15] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 0, 24] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [8, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 15, 9] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 23, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.upC 25 0 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [29, 27, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [27, 23, 15] (by decide)),(m.upC 31 0 [27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.sepC 38 (by decide))⟩,⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 0 [46, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩,⟨(m.sepC 48 (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 33, 17] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [58, 54, 30] (by decide))⟩,⟨(m.upC 62 1 [54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 6 1 (by decide))⟩⟩,⟨⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 9 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩,⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 16 0 (by decide))⟩,⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),(m.bitC 25 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩,⟨(m.bitC 25 4 (by decide)),(m.bitC 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 27 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 3 (by decide)),(m.bitC 28 4 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩⟩,⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩,⟨⟨(m.bitC 50 0 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 4 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩,⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩,⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,151736094461966,81369497767951,310099059052560,327691245096977,362875617185810,433244361363475,327692318838804,433245435105301,362878838411286,433247582588951,59379265671194,332092513292315,340888606314524,393665701318686,94567933251615,367281180872736,376077810765857,393671070552098,19596021795,23354118180,27649085477,55572729895,62015180840,53959954473,57720410154,62015377451,62015639596,57718050861,178140481753135,230917039886384,195734815412273,230919187501106,477242008440883,512430675628085,477242006474806,512426378563639,28725579832,398961164933269543421546554,55572860987,58794086460,63089053757,55033827390,63089119295,63089512512,63086891073,34536232497912903700547,178141555494980,204530908565573,169343313154118,239718501879879,486040249208904,521224621297737,521223547293770,521227842523211,486039173369932,21745864782,25503961168,29798928466,21206896724,56109797462,59867893848,64162861146,55570829404,32174977212080062009437,208931102888030,208930563919967,477245766996064,490440443531361,543217001664610,477245765029987,472846644777060,208932176760933,204533591281766,208931637792871,490441517404264,486042933760105,34536448719079703908458,244119770468459,261713567125612,525629111111789,512434432610414,525628574109807,543222907768944,525628572143729,244120844341362,239722258862195,244120305373300,525630184984693,525629647851638,525629646016631,31947657336,33021399161,31410196602,31409672315,31408623740,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26576785540,22281818245,66311590022,67385331847,65774129288,65773605001,65772556426,67385397387,66311000204,66310475917,66309427342,67384742031,67383169168,60940718225,302267762492004626020765842,274909317206163,274909316681876,274909315633301,257312835670166,257312834621591,257308539654296,556419732115609,547622564827290,547622564303003,547622563254428,556418657849501,556418656276638,538822175264927,538817880297632,279307900653729,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,543220758712490,543216463745195,279309511921836,274910928015533,274910926442670,279308974526639,279308974002352,279308972953777,270508584964274,270504289996979,560818852565172,556420268658869,556420268134582,560818315169975,560818314645688,379611858025047785011482810,35421892403824187412669,309522645737434884140306628,295005647204103767823323335,3367337155829698736959615799501,311907879299243541086212303,23909610725211147210960,4026765522,6174249171,10469216468,36780085462,38390698200,40538181850,44833149148,3490025694,4026896608,7248122082,11543089380,37853958374,38390829288,41612054762,45907022060,129756600832237,129756063437038,129756062912751,402469848453360,398071264547057,398071264022770,402469311058163,402469310533876,391704363136410020340699381,31289353326164871090422,33650536567599693697271,394124871286943072905269496,33945864629959086248185,191337842970874,200133935993083,186939257491708,472847183614205,481643276636414,481643813507328,472846644646145,481642737668354,235322603573507,222127925072132,508035851194629,508035312226567,110874169608,86178107657,3179177518985515584926566912266,26714110299565811962124,37635807919851809476878,379619974628471217820340496,257527913381994995692802322,111947714835,111947911445,102821105942,110876397847,20203726429766389912307142815322397,114094936350,4209126706414113260082641113375,29856974723800339790458176694391072,25475964284228668315065503156441379,461828554846805744978694437,494455678061052546466844967,2297839181240535331792960917800,23041778044314926414897535674814762,295012731600610359648588076,2139382855178826834701491671341,2436553755900015486631912182062,113021456687,116241895728,116243075381,301056917940763964056211767,5709682305685905030576451060872606052309700920,36750364204313750999354,461828554846805749273661756,295010370147117758516138302,278084965896596592349352256,19797493857452180284986300823703877,31288614639056880046407,102284235081,2436495720376259463441191375178,297423793991242605182685515,28042366043830084112717,229723062631056051436032334,301057360662582140735721810,309521760131563357258617171,102284431700,2466273990020326973536880857430,110337495383,478750269027835068952154456,484784271504135513069195610,102285480284,3819501137640591710,295004909280271238586569056,301050571450086497807700321,308304126367774272855937378,2525627403204806843238224007523,113022505316,27747218134252147839334,2535609513438380717716632736103,37783417958417406103913,309521760131528172886528362,470287788290532664729211244,2535609512110035022425957601645,105505984878,20771653705709708188292620749050225,67797605706495997883648211980384342389,301058836672367999631790454,301055294375075096216506745,84567036283,3119739471842978618173023195516,664302963572076130396118206641637491347837,2535602259293131225968621687166,3773371812585659403319760785792,309522645683402684265075073,27009186215327559356802,2535602258555153365631918969219,309521760077484981921517957,309521760077451992008266118,170161387157184808187556202357419348363,111948763532,301056475002715806500065678,20771653702081897369456455469699479,37783526058004213338521,102286004635,37192671763905632932253,111950074270,102284038559,2139382855178826834700954407328,2535602259293131203978389131681,284130628156466261864092066,25475964356764217491936660864536996,193449531919818659144962469,114095002022,295012731672674566863458727,309522645665377284733538728,2515715418195150098764623778219,2079960525695456527984223687084,2377066133794935306396789117359,2466266734841771506305476989363,297430878405763610013012404,2535609513438380695724521132470,2466273982050450724810612576698,37634654943360616010173,2535609513438380711117683921342,309522645683349892941975999,309521760131528172617109953,295011697718145550341771714,2495908377567178661045159596484,37192671561568915329478,301056916859763688808911303,3763492480381408740881655828936,37192960000856571285963,37488324078818037895632,37487819638276377055698,307100217846256132972483028,25475914766626949163754738743677398,244588337076039802588686110225809773017,696982703330798953933988280747377105998302,30830530399284500837764638853992928,3109780340941191454815375233505,28558900509164714133691707377095138,37783526084399740719587,4159629665732441675994727584228,16877015031739133515244394089550309,309521759915355386745229798,2050233034920795848607724900840,301058836456188620449812970,291381673758449879160754670,250274653576205597506572785,3773395991840173693417729036786,70456386216624323759461067773664432630,250275686881884169804550651,309521760131547963826409980,111946928637,2535602259293131199580342620670,2198811232685478125122112393727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2344837662382717211943710876157246253997252681667641943850430985597212822664773232381865450732980350142549894462433033579300378994579509460801854647296982821621088794364419695694421396576087517631372564506714435358665803692935408337640528418370405729059206617863739248787838299740411179448829856698643650780564920319599407459878845438954970298581803846992404214197884595983317551868814502501572842627022224375201274871000180632434955845602047854190670910749095939573885683377388329203101834991763569926291294213655096263932223754379247104776930232490915072345578897570137188959769013776253076018740768017788092109897095224351484138477549528356836867074530766307171721176878925955068538343955064250052118022736229130840737017288559670475538074226721562042541162277827513856290947869322660821840708218250239229581943553322108053770339915192549452365977279235862233655882511492141673161311129187708399020640084253060784068623205680372891438745162959474832692231764136384932154884400680573129855827538931308460279336183091249614683995953320705026997297424661498975006501662553290214362270618221169870936114266623500519180041138142563671390791659625894500329960269803970284664973343244361836970294056811106483216917254128567860463480668652967002204685121323419265808125941393684062066897392753318933252099245930739487750348975509920480121185489203863586581385899459737975955362771189446088533659745072148007535873443146113508909714708703018110345038783859369232003075555728786953014050096261433459769641375227126443077531794222620971512177296435834163003544103402673587997719203418683392738104675629006212262153887169011640778146427129206683377756385954594339875482820482122051238497034609521775718693843099868530206121983393395503118381880771270734629282757907134606891353748333968206084912052525288810479441691844399731500595448424970323640867119228914573133945165882610919899355172465598299398069297345747913520781447973993117276481234676035615812493868900054000055015444154134523035179535506570450281698751969794583571148865677102361383622334893782893941797957915359924328076525066434717652955361645602209002009420470234876596177206820140611473598559872770725559600655433654444410810937332729060875428766871970724775304330912264309749880623958089905973429166689373598847993412604203894996953444257733831240296362018723350632247991529275536835513819659010833678555049756170753159585243812071695681249226345303736735391112736651008100429746649615741842717963364707882068156141419089883878055421195637958011565084934555677350594642176718842928665992091449923044244803990922160290516260804775218595544906096737923950731289786942720087299586536945051789042302962709182487818294376900184767611631956096134960551946606279738388136275340933375289409131301898518308204470913503668307048817712730597068233408006474746124632409495456592624794213257662968772030993703317252080227239357330900462208505349530781037908489442293315792983886347794864325889428381935192600063679104787179985613780620509699411619531278046689902278466086772649987483971044557437832080050561922991497340543368604654066304400598755846475987228708852659015907059787152693710761021253961189932126652551690187224733442440232850525774358993415815155622408661611352140728470191072962491527389938814191827984068326175743997669357131010159114310137216838549613483326093942717480386632576873579789024072636535106743083382991846326364003398711219610315567023355063074340896360227447897210224523293747494839366593803716533884371039705537499572539663366212527584491058391416484051332480645121058667933587889185204730732260032297762663045981710502158250105705554258306275699410584920794254274546273812981916632079566161685404271818387972125340530741698701719688352014931164505805548849645706293729969551461457295226533784821852959940334361433780820723614041243885937233236701001290553754093509448666213362703285161959547765212712560939032910711421447095570229246681301969786904942343894067270381626156893119585461752264825003657622355963138936848555267694994488994879960021746806424232437404969458261883349872747369759625378418926379188386204209857589598567442858137586110033134435392145094177034685585625277932323286587939228565962484756367874769616412957468504798408514134045658137896157186)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [115170382342,37783526084388465644041,37783526090996810486282,2436495720376259463445487063563,461828554846790351815905805,37783526090985535410702,37783489961027002372623,37635916008439206875667,30992789678531565876414272769593876,30830520495764186554687255288386070,116242420247,1938453072505124126963317885601132298506777,4169522296563628091306930737698,479948568225676996370371108,301058541254246842370396711,3050483746679072892039956402732,297423793991242607867564590,479958604479581744309408304,70457359891139638563532955323616924211,4120019202840080170389483819573,696982703006230821012279327862065770959414,2535602258555153304059267813943,25475914766627096899847914417197630,30830530399284500837764636974944833,301058836672297609680687686,3783299521304960605267365433928,2416735828444972180940004954697,295005647204108173386584650,114097164875,115168154188,3119720129029576518541408604750,4594210436187886162,4129908222390964493305439720020,2535607095586705468456820970069,195868859424670205243167318,227305210955793596409877080,276871759909884336914338394,250275096676392127540925022,116242879072,25475914766626949163759140548285025,30830530399284500837764638585557602,29856974740725743914825768682164836,3109858930269051490465220039271,309522350535497500080345704,459410555597551108461859434,3763492480676610742045980365419,297422908529501671078990444,28558900509164714133691705498047086,102283252335,3773352469772257303688145932912,696982703574088768684406086027454928884348,30550780918099388043903,115169989248,379621450313938518376616578,28558900509164714133691707108659843,16795697236111733224310114855850633,23041728506161468258095874416710282,2842457828299892150154004599436,85080734083956028483959120700346536590,3367345621852282965716307153551,301050571432061101766021810,25962752060549764298615999131325205,526603042376895818915581031420781098050475444233015454272884478757,3783299521305122734857977959317,102821303190,93547345720580386363866311008408348367397657154462,37783472038993911976866,3783299521305122770042350048163,2080014525801965732134944946546010033034148,250273177998602546657006563,4288379048182891887775764714469,30911659965154702896478035426972647,3763492480381408725488492254185,2466271570988042082564615312362,1897365583239721411843736602698518144602366458197338999923401191748183563359392767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 12450820111883503816957826259243907515640931592683236160101007423723233017124396646205994705847739339442595868568579694042732708015751304675388011622667256447252099333799895978462626590881368140131459543304423418764515753045238432434182469160982401957081373764439467919272562264962028554361898031792763111416120135256881703120838627469613979986817485775662114775284527354238570122081173050503861173642121897396635563210686534649011530870362774408784437080245404174003450097626353981287036755549335779246747499501300258298547497840564193708922138376341743606823037895555099716131198980997574257630807236383682480957898805327152211338797629043095079742989073799192847124510324049492602408517031922157988181714261162900311878218604135371291894169421192694133677753393222076359145659362560819200756832008992400519367756995923356324698235353970365084018370894297207396775074426152546484906672996502025441623427864647916457900682676837023815238611992143754846148647080575638447347957315124059810760815434239592255933195811674197194974006977708375166188593715854910863543271466820460746394727208492093112783057935406098903005589221789129044841407063739486188502541165316876613260010231005531381415908819112467947300609315005712678176988568430456380480520628803970198728193629601846052051997641736083454499143125360944219761619223383542679244351600108489449253943161410268611547523016065282767613413309208358125747724953810625943420796575054160761344699273788241013302411493939254511075756628456686991263781325013681892876103751260311382490738435072837138215282279059297296863644958614906583602896686042105798388094555085768812585875979619880489059078574260776019327317973255606872351009236887484147527614399146476724107176467240094557862598143925824859074439205031665229307687525132681917609261500413887358902322205036397642912895753316809336272448699902413685084536405474073730899071263583018849045997094765491507791253491137915372095067004845018797511598512285765967356470724051823210962069739544892201761353740950993268238867666080801380154652908317133603385702331806092202222694429321867490248299371658610530447857961644034969795680694187909356138023666268680925268665412208208331204314289305042749792877014391674831961297330509167779329209308255673492861646852531212407940616070950645132975095189785926948416654117935543281879894456772932787192012203006581907865358371687927884086999146025200735301456700376916258200620625695372808535899635174316931795016078956678557105855482118277048253364385543567714338089669014217998563740413584354597555716167675713184544886227488959014089450592991596847317954926549324788152578363563656430626898597478371877388856666956131457321781660264254492172638195462994911795051664873327397500215531794030995346168539552561245515413290526235625204370595431838872608723317237487006175776482409226302289873387317421602941523759325398337834124651379663405135299812997073493198369737776109307721348631278962075243713333555975681423206062579516500068742331697640654011628777146345298631934096339877991443542676404060051933800978139851059559614351471175467506884402256336337994412493770331846261748662749)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3169340499331282296842927215648,3109780340941191465814249509925,25962752021863695313034906650448934,3763492480381300654490599134247,3763492480381300654491941311528,25962752096817538850997489246409770,111947453499,3179160593728676871368181158973,11419353725656785444807899293018597212816315518,3763492480381408776077034001535,36749337333016075900034,3109852885197285618142229107843,67798417171261757632956485501488141447,93547211687426816537509967938535892276201648985273,305885979580639835958940858,3729382960772814035,305885979562621034839184608,114094019830,309522350517430315079472375,305894981663805400258057465,11419370059210397649854145534999753937690465530,110873253164,295005647186089369313842518,37783273852029718992216,93547211687426816537628863383307493171297531106651,253900692985116129179112797,766338758143400481075606582018190617094352922334893412,28558900526089675536221329599468904,2080014525801965717620751525415156205393300,2535602258997712979467032630677,461828554846790343225611673,28272909890471420425169761255079907335628179148686618260992479818194785708,6277847117672846476499920663754033801421567869868070311387,766338758143400481075363183183697017809489922263782877,3451282945614260638376212239883056052053839743691760894157765575874029,231611678105852581719341265182490942454920849814374818860957692388762775885311]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 50060666513333244145007203066854438299068812351040269455463669290891192433211737669153168858818940726735883982775728483544572822928260184438399472989480824428266965783151938466077428782493826653025135292375121668955383101284044578752700507810515907127560143338648362766636819336300648778128399184756803770688414433052583261045478985821580684931373892457022285853929380735070933578544915968811448901828069453142685228577655598653107057544004044539786624635846151609005483375798848338847579662239180144249947605793746157907451798184714789462873083555721922809507439194144518746839037010931573931930175459976974402355214843386129884651807557447756616962047278114982702641854065410874215335340089243708215743626871717338435561351601964786134936782650925576226914146517192462279555800138030024650408907002256869038697471770415517205908927315343493890509231875142903691099713524474746714922651636897171128079760662067919937925227360087921875229330580495431036357662075868865797451960711428950871202802712629818911191248349317260238024783827918375863597637835889648298784023463051959704682838527429177696048816928008424764586352238661149881531966951575199033638909189390888821124671585414682122208496999170059637596172745529821399924757345395759859217960497213523592166611074659027013609293046893706855016084957809964681708711247738946111296691847091117367383255861208199695966197067875450311049409714140509381502979052553782888643003301669254724612385348400306301382530219383458912128143946070450472881298468038640044201427019459238343159939531722422502426797526583223730697028367576279657180947986282427296819441243150713324651231845323666102148303868730584329855028461751475880094190879369504845917058014623266292236760100872237618304132413974394403195009745753809706264808193044903587508886826747098994387546471681266743156744769596596714874064284578409093189095967957829573253517790585953329774662970529863972783421053834914663864571444423447940471630146676089457275089684043449038940505632181576842699878841236797727255329841443972794690143120451871854530853564750270945804838241111007510556275089604573771951452543919235984874567373450635639686182757854319815633943218628321544142867103882916504924914954528589915930728112931797262857465018815877981841049774959187760730391528930676452308389345109230637388483872139135218094483956237654098765176480194046862441532276996321883176157623992376522729620805642652675198721289126208245811359098171568151861373117164656352094867659975785540832572219691453000299327168595921757859219852981954999787492388786220885180872079179916241411710571449532989926736506364963678904146420408133661970820119740031893940754326453588841117832220518133670351290612856611210976471320086119791634553311585390813589688338891920763755686129353899578699237130438148681801008786466113689142183891757018892135284762049108348422799545574487467783510617349037852936328731024988725392435436322920)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2416716485041508486718147040785,29856974723799011120428926998320702,309522350535497504375313983,24583548243775866126092999677253193,305885979562621037255628440,295005647150034184015812259,766338758143422262471214325587295927870340052777080572,2535607095586795566837647447805,67797605706496000835523644320311875330,309522350535497500080346883,421299188236593499711561896275112982212114743267503281620005066505,111949289226,2466271563903663596975080740619,680645824944624516937202231289189549872916,696973397761173752458366480077895551162139,30992789678531565876407676504610588,29856974723800339718409370964760350,379620269776376397172643615,37192743583977506772771,37192743713720954689318,3783299521304906568672933287719,26043881735241000870702729293338414,85080896283817780883480220993607145263,304674690433802035743037232,696981374102783361978372380764608531011378,116241962803,277154422952952319776017004200585205560,114096772921,2436495720376259463439580763962,23909826915584906827580,33649779844097590302528,35420667275173707650882,20284846164662158320711406885869381,23909718829193849739079,33059484033738884519754,23041728536384761322409794609125200,23909772878986988361553,32321614270791040505683,3783299521305050712447506159444,696981373615698460698393135481845781010262,3763492480381300700669818607447,25962752021863695313034906650056536,696970071039894946381681397786508253992793,2436488466673677744489534003034,37191554706249824999260,34240472037204135483230,3793203037191682791817545258849,3773395996563116707419159271266,3763492480676610709047746140003,32026394321216353146725,25962752021863695313034906650318694,37486702611429177890664,459410703171527897864083306,421299188261089483122590088494768935532640813331275027722913355627,3451291181574281239184925144539878525965066437682345944308444738525037,3451291181574673605939718470695968698175225785511134892659861925828462,3451291181574649071043826348568458179298855008716742588537501815576431,3451282952244057165222251513737838038662522167199936052632543132817264,51428123617904954418592107574736224051070078295004422677108593,421300393930591119372306260096994922854306136405117226590816606066,421299188261080506579712018941664292892925955661174769807390578547,3451282952243689291454060465260654331823402864585190942755346600335220,3451282949029788709949477636497823681770037614326741116715540274911093,421299188334685194986829220138672381107098755196228646715687606134,3451282949029445389039033476111244781086191522094214262348143045547895,3451282950234845108597982014133274382291057652835249812556995019839352,3451282952243909985773336879362155911037607872970981457668269753145209,3451282953047354520898887048701984830698308309941838174167457967544186,421299188530832643557812557079250835167804819372485897971106223995,421299188530856596839076008765246725168487942489924275754580744062,421299188261089490795652101334628220494513870831967349738715387776,3763492480381408751883483223938,188758245818256041771140290495912908676,34535655966782998517637,31583672463447323907974,29517529023204852635527,30107896891158669957000,309522645737445879256586121,36750039967126250624906,36750112020318482077579,31436639013189729228684,442485446296811935570007949,442483380261475680100226958,336094070185619924984600463,355439244482730615270086544,423142632894712303955416977,3451282953649882691792182600320748631145320274347477695438370114541459,379621450313938522672109460,295005647186089374683273109,297422908529495076428683158,308303240906033340366493591,279289906697023172663089048,3763492480381408787059264886681,3763491271455481050856539723674,3109856503562975099229216085915,493256788495342665231177628,493257378863210619048630173,4090272371908672979719595071391,4090296559280619463344416561057,4209143638755366494641562392483,115168221092,113023031205,475123491568991181428037543,489619974782594029768021929,109798987690,109800363947,421299188359172195278043557964207345420380189838015498348259088300,421299188359172195278043557964207345420380187771980162092789307309,421299188359172195278043557964207345420388653646918374059569747886,421299188359172195278043557964207345420380177736843295198173042607,421299188359172195278043557964207345420380188952571782810200610736,421299188359172195278043557964207345440202947830402146233003972529,421299188359172195278043557964207345420380188067128067272142133170,421299188359172195278043557964207345420380179802986722250263009203,3451282951038338623717732826842786574089531463870474427028140073064372,3451291181574526423500571664758111818869964900800200972915500469098422,3451282951038338623717732826842786573683754511526245503625050878121911,3451282951038338623717732826842786574576309294358114517202875714541496,3451282951038485785198215581053682773453416057917935974836207491127225,3451282952243934517678996829927491678233632059281328401674286316558266,3451282951038338623717732826842786573683754521197652060542084276033468,30255578934535570724797,34682797512225863112638,4863988760683452353,4863953572553267140,4863988756925355975,51428123453277025217091037211293502077882260957052041920681930,51428123453277025217091033887331066771484166797420763680774093,51428123453277025217091037211293482256334522555592093438220240,37783417951811477477330,2416677798529620899475105159124,3451282950234428206953142483179673649735427305078545268547017077856213,35420883269812655396823,3451282942601178239618332891831637553484339419970919372903726657214427,421299188261080506579712018941664292892939257091817487701193431007,285340734711818994744170464,3451282946618621435967831231722267822249145932140343838300473157130210,308303093296032159240263654,2476148492572930182314990344167,2436534410725430145565474789352,2525695107773648276458404780009,28272909928325458312902160893014429207124362587516332892437047370624964586,34240472021809630517228,34240327906621554661358,3763492480381300689674971224047,270825064199759061132023793,504140958497269177328211954,302267467019820483630143476,99064256501,85080896313483610685307660605618067447,2416739461273719753907621894138,27156778182317086840828,28272909865788852138953382319133956172692249446447394688645852029336328191]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 88335158434112009559895792167479105043626156688659851540746580642685776581152676671751748338682714270702003551812064107280676426480222793060794600565301121222800817483109341094221596064514604531273272715446079857243965971488630067839828197926346022613982887983959189266565738992394408674165434246469284204558815898735719302473483589812947815415490846570071350522548776417060627569118494639404266736151637554324375117839084506648145945058371260081552323005449014348022834100509199498820610934921139906837043313842871083720462125648927512626092467834169783683379865109267187956274320475013674020932070074783091520545268371480403939014581466591817058189428015558504439147260811182878157694366605901124544784210365554603538408388646628366106352808524864971716654753466098617496806993387636166401318305498420566225243078953829452029840119995697743504572693866917388706776559573809080825628656899806338070584882970272812037534935901487207169101208444595281639721442715121176679360152216371108973162954604241527821586024083356634929231188858708119778806875386743125206293679452469918411186468357545570990868165421104842657794529259485178043882886328586967087629271811229952290111707450402878534627954876315941163392396275551888130218064982814611289841814608084483626246568048332791829306782801624894683616950572802333381607549613297113474903778829061132565101875367530075013419449676444525643293039342768708654773479974416935138452416835125717081812586947770883483216943423341783952643695187387184939706935075370177157900558208199601300229971945634851622877415180422460239528827283595170520160111691576003408670068976588403386007252915039413896638026907983405099277590258415573923805683291966914043539371208650716894580401483756584802579321074280543701963970014978918128024911345945847236280451843617246545624384737066299097964986670230551006484288649908687530773597360086396656997993870370546512918458958562548251720665229521092134027577121360756045960264769844522858196482198643712959343140671800115509072230008617920013344981666297193862063722274183056861877789611250048008568642027291353386625192921796787834554422795274829795536797449781727846450970320599615456926331100325605726993256043156176372755219801329940514559987625673842495777879144965959978442889548000513224088127800322742899796246843243620214608765124416099923734307962284909040431691298021831597390228558383767204855316184601424549255986619234830160201125461882196896208023307973813531018557162817291135301408926702447170109166445149480244984186051035870403789752664938176490325937280170627165888029194197976202185750014712671856894268998518262968203296100873752708434345161592816841754742739995376383141226961537755294011847056200670700688349664928745874769739654019407983660027966600914858803279985929470595514991479725059346825387445150268074287936605709055897817377226072754218188045288709878040041024392452707530573602688602812071031624459958167475246460576358233108919260474947345679710389429380095746069497538010571073017710281957247015976515725094335041583223485964284613839118472573676912495908068110356678665128724160522113916047792079946590884299495021870796560508140241385725695270771334185657356421039505869836902450947971918674864261489441853440179233449400212785861423589830004116844199608406422375382695300757529539797914624095660711317088773931874173174162518082002455642252135806117852298573999785232347456229021081112178120060664999236941196661598390189329794144782694536810279602863572501553877532625319679813840669648)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451282942601178239618332802628656759361846853828046282310280096421888,2416739461273719729718365952001,388084079814264776556419074,17039478995369703277653095779545717292116383748,2436488466673677744489534298117,85080896313483610685307660605617281032,421299188261113437499979768178942987870497927129244412193432049674,85080896313483610685307660606423373835,411048357058066173695498253,290175256011325970941253647,166173297343346817027320409715485775888,279811905220486822755186768686405523474,10385851615280202687426567234557975,3451282949029788718928943696258891211213477226535583989481589818955805,37191933081186291554341,3921925832277013384419533461543,82955900968,27585225980556892053241344731945001,37783490024808610928683,285334240448990937893738541,95841589294,3109852882245806566348700850223,3109858921414632362678089488432,37191734672094974875698,1822468997229237788991648176183,2297837972314715717163786213433,2535609513438380746312258525243,2297896001934901052658784933948,3451282951641087524855477253461385066832829512411600745911254707509309,297428516934256610371115070,37487080986365644445760,51428123617904954418592107574736224051070078295004422677108804,27009258248725089687622,297428959638095568348846153,309522645683378491520424010,3109856503562993133419739551819,35420847241015636498509,35420883505112438839375,1897362868479125541161058390721301500243968412512521427483593710904496742095296594,3451282947020552118435161932095753453548494783695911020897839296190547,1897362867926904950287807302680584372963335975246635306987002214564977693820885076,259947093583189105867266134,2297859734160186512993977931863,30992789678531565876414268742539352,290175255524937218701301849,24339961226686310250395827815454811,29856964820279730287453196325001320,301058541308287839143499882,229723062631075845329590379,301050571432054504695732332,34093618750726335109233,3451282942601178239618333159440579935851817118399538644684066339592306,2436487257009826217531498338420,3793161928547610526922280999033,461828407020607583086942330,421299188604392429519375222281116268728188947336000670944069589120,4050661917871631396599383660674,85080734083981415483268999769270229124,3423140386208716936,304682366206947704148236426,23041728536384761700718761183352973,85080571794990405781694210867874371732,3451282950235041279999834260921900956635119042022543508186033912977557,421299188530856596839076008765246725168487942489924275754580744343,17525824341162468728607610947967131,261155133526676654541412509,421299188334649269084152753695969592835855654144974505587726260382,31288920883831541242016,23204334450932379557535878146889890,23203690676168195185877944975693988,493260478438632557954406567,696982703330798934589699265315005591984296,3763492480381246631086010570923,3763492480381408725489834432685,24339485792427016597706669793253551,421299188334649276757214766535828877797728711645666827603528292528,28272909954657347879610902130209242654223926544556264803415791316092491953,309521760167585557207357618,421299188677952215480937887482316926031403788149700148808882493621,33059303711606328694967,2466272778140577997043098491065,301058836456188616423282874,270830820106540948193810622,3763491271455481086042254514369,3109856504005751019983640271042,631635859755516942799583184777927449516229,696981374102783336583550101968689448753350,2466267935355065087440246282440,25962752060549764298615998326020299,3763492480381156539303864473804,295005647150023188899535055,2535602259293131206177143953617,309521760131583148199024851,28272909954657347928665725214683954566907687204473520124202682921962608853,2535602259293131225964594632918,309521760131563356989200600,36306507388855183972570,301058097577522590191425755,2436557382677474330519436204252,28558890586300848794977315641628894,28272963879485187057687169962175773362503354735558106308515303072960780512,421299188653489156778795485842270765439629843923527137447811913955,421299188604293653931126999336893858784593190353905156427300641000,51428123608922565177139525620491984541510062649730239111796969,244588336937372382973137612716209871082,421300393930582136983064807515040678614796576389471952407251294443,421299188604392429519375222280450518786609294042866633890824362222,3451282953047182842487290476851888736718975681376001168174532076148982,421299188334673223461542433380143645173712767942943890058244954359,3451282953449383271107480868248280156412811819935643720524615427987705,51428123608934622744064358188531557469065712191111222711458043,3525934928721257509079556954364,31288416254140858669311,37488107906035924113666,25680714304861597833476,362686601186334227162306822,51428123576005894728771117264213885424343318545998320568801544,421299187844232737074948796886239657268532297701232454389885475084,51428123516134749226275161149576441882018686297814393823336721,3451282951440342818078346962266423492417545194922281656545008270874902,309522350373304133230172439,2377054044537694143155753457946,25533338594227804313884,4486124022847379742,2228552016921805903403476588832,256318840042486368486103329,2535609513290716715120078395684,170161387176995477069626962895728023848,295005647204103770776639785,270826097397764715659139373,74445774203715786664649797383481399599,36749301299813494135089,257528356446190115056556342,67797524626382444011397843746247809336,3367337155682124784364033808698,28272977359459926998025958292365315826422107937185785673693577215875127612,459410703171492704633395518,304675872592684220108511552,19959713518990767974763075358464322,307094167260240339969448259,1383071049058662320987088582429912394996038,4728307938215592944715457995365783331179534663,231611678321568363790523322994770245854549738781264966318911556056712683100488,256314707251099346485909836,3644650234838800546445638768975,3763492480380742148762907875665,243021246520722781740603732,34481304688683962324103680413309275,2297839182273679124903813585244,253908023169185270478725872963636599134,37634654943364911503725,227305210955804590183979374,37192960029470452226416,421299188310153285673124561475648863258160296931387464376667511154,304682366351142062699190650,3451282950837765646248263322780977994039739836968738893061285699557755,51428123453277025217091040534363471704105584103341408836819324,421299188334688189238308701826026050906399785189822360831984048510,35421856282648058960255,3451282942601178239618333204042070332913132746667718117914873969940866,37783417916627104864643,37783417958408547637636,3451282942601178239618332668786069954587629642638320948941245425555845,459410703171512495842433414,302264220284781502705277319,295004614078322860752017800,297430878387744801109088649,459410555597586292834474378,2535609513881102575493447621003,459410555597559907776633228,459410703171527889005484431,259946208121428378947197330,513811036672437910421019027,279289021235282238562310548,291384329711228145885452695,421299188530796725693573512809797837666525271150810128881080506780,4209143639198070324804252408221,3451282944208214375566387409616073564411576649924232118062124410771872,4090276000014495575089557379489,28272909938199289199453216777590232133186029602970092839589681705784351138,29856964834787577992600495460948387,10304553583165017636569135665093028,23041778053986333224013949181925797,23041778062452503310179474363816358,20608176124192823071773857920719271,28272909931614257127580008539544701062355662842465763905772199343945587112,9087618921352024811390322480585129,3451287890564381854283787721011386181503723470212328886827288655305134,10142205168611741242949953351457199,85080896363065285472934564519535352240,85080734083947566003203784101304637873,85080734083962073113039159651401111986,70456386216586847059251190246918003123,83085512351595613066579389929799948724,2227044420476902056935878351458190743509429,14274186705065594804948363146619334659224279478,128617809089700860333219428829049656055407378110907,124232813523199499542396869181042300533244967459260,20608740705845667904280375639939518,37045548195469024041408,26566410085638273341890,1743228743095197694121862142404,37488324114002409986505,3109858921414614328486222698954,37191734672094975072715,309521759915375181981063628,2080014525801965732132583763304575209904589,461847149182795861154798031,28272909901990755918090885900578662795156086578276799716874064236022503888,307104350925728376260303314,2228535090779487476296339364307,421299992245125899704653962783194822929225039374717631285846514133,212796772756690750714386902,3451289536070140663967221030565100747375520916227136582520234553809367,309521759915322405422930392,430393531643407235837729242,305894244640800547561445852,379621450422038109479049696,307102578525087812459993570,35420883443539787684326,2436488466673623688094765652455,2436488466673623688095570958824,1822460533715320677875035838953,28272909938200293339541517862146135097861079885599368594620832281250404843,296213834703536110908840429,421300193063311638832514096323896892624823767883120954757752986096,2535607095586795531661597350385,421299188334649269084152753695969592944798006888304007690872330738,28272909906927269590054504027043570342827975833966312282853536865031461364,2525695107773648283055474547189,28272909900345251360769679492959059521007076571207098569321647922486352375,20771663609229431508916930535135737,3783299521305050719057461844475,1842265156787323341012868405756,37783489987422799665663]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 37666763212710398795324431392933440448416827638353307487457489387398154943158482608458488789503609238443138763732993030396188334891240158308622039381953198824861456290457329623632378308115765799670337558886658804196920762067254763827285820327407982875191698333663131246923854530676240811546617244219102734263991120002157975473388717658178673836983059216662417080930515947209713213687103541435339555707128043168528881376128009109300581312209941046976350429408294487126861899962398350952392050983133614688077498258474360642230091209927237184390082189670700803658044806964475396841140603980080909866993282908557650292988285060746042594147640037782310213999066611684820459538364257547629129365464658066717807475161234810616276442471851066084412832794378276976480284898398601424435627766057530372584847106759722881668100561201294861832756203537339776796486998894510078059248707586645896228613463317227377702712590293354046055136636564184950920243592290126041738174041576953222999750422314646411036109969490027066735178293328558866733745477672917864052166935289430318411689917234747782308498416503754306930466524635148855539372532225419990144468472421609115647518980633160804464734846768758706747024436767332596919775198013271706291626105075883856234954956886850227379992068748609610988311410868688245249995931503071291715798630871611684241563661845364224795159220998931021459480933031489393287566717692331076488705687769239482611015120299093260136839633066741667153478957777595742449104589870502367185537727179634010386276328543293375185200429531341575413396287935068286158511149731915411226871461611508012071568681978894765959062670437853795985650371002538442461570546876370775225837220541626994800719737568709272180191969539833873082508638713329974077904354708982580455583464373950033608408736054101958548001319490204248541361698620627909258479560014434435785754187920188323439574766955701133881669480767601891786138998061215328357144052191187824781670175784150788787400241017613834897589886568810937749611533460859808161633603861479768771461085330719751004037588085833820235325805794152898882270146830870859045286942861690278484292229523111251889361450917490580670961822057523818722827773359137965201950124156499007856974050444227228943222942056073649942938126596950591815578396801880570124596400576182768612102228458654559751376363109025902847881841080022514452665569240037298919967671602985117227975594339450350142818989414706399698207465214361443758697048114319008943497726626684596388745151087956210936936049144473114818747818938149896087215300429705256358372679742112268716288540257313842087071042119321324184425835675754750654987239961411620485883968359370177280520925212149574127385482255418701332589813914456530237453814145707394664007249426350194574957597123295996075926491883943341152578988462390551360965416062390811330072869818556901226826631102207038006755628654349937555472002617995987665751967487725224566264818748804483342817361007456150154438559327594387065095840389846008043525972994899602079652885634217983288974515080704370055605613389619558913292124714412627059575080375744051969225084430960631971408610171156540080086666709575892053178375498798888155879566853433001763300562296582692656385692808123416213274978092047231446654497422111483009518746642736710037940285990463296545847813020240443431670710537611887954943315245049012090913383991776920286893167220637893234252864881174591786530946817685847588583985537685246199190622128480912163991078965803200534372223691818215528916511731367920581639991233073356670529280913787763803294473645772896350720636503112962366171732774968175115645366532398541037512900796362844371169781968493559873139532008232893530268138250002523870097365156841687386103367247952556539667722190445536206233413963053289752346860329982957983248552198780056550170298425708668857002682186169301187389831576207751959967540888651344643564)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2535609513438380704520614156800,23041778062448813961316353404705281,26566410217580742482435,276871169560024181851691524,309522645737445878182713862,305885979580635433348995591,301050276284162520556804616,28272909938199691007524067486721782824909772196835564204037605268806081033,37272306354354142867972021413906551431710042626571,309522645737434879845341708,2218597719509165467968665033229,23319278795876943829519,33059411971728812841490,22433835080338885351956,37486918810581583501847,270825949751560991858006553,23319422911065019685403,2832519253416520878227651762724,309522645665377289028508197,2535609513290770771524779252262,2971186667866800910915966474793,20771653681523959663336487344151084,421299188653489156778795485842936515381209499725418368525556161072,231611678213667685819657572043164456657091662600338024856321618849514826668595,3451282948627882481552613875190905117511217074471013989691094375242297,309521760077484977357625915,2535609513438380717723344640631,84416120086088964778120943507185506937,2535609512109962956029384202874,51428123561032079525080498796793639878984224411870887580441215,85080896432393562271902303833058974338,421299188334574438738730554812001504004242383594230515444332010115,231611678348516789917075627120667473642147680315647906656424011326640347847302,421299188064918081270343299868194591471251626037579398684020218507,297422760703314519340653197,2466199027616472814692344634025,17526131376891973987564163433011886,37549733305516216919355087254947757763032488670834185838087652401700084441,28272909954654937472508595780556885440967641042203646127434052928663362351,3451292827882920550795755321226990881302772569457083149629315762527166,51428123596963097457277599659795624083073441391966516270767090,3496097430124663032834954894323,275659439492966401151474676,231611677917108272481000537297540405650587762964882513849838050153270980025336,51428123561032079525080498796793639878979649511249810991913980,1355845140529606680952472286009100484779007]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 673791994106601022033938442325528215002300271724329851020178411856365647626818690489649706472910976253883638533289159506539134742941836740387452994814555015775863657141832030812257060282757109953622008195400175795325951129179214341853333100391376215304427415163628077100376567294146907687717198963043748347690890459374521468834740130436532857185041406764659431658063891300778675190170949468170633504570054077999383171446319659341663827583750395595903854324601900978158520246537742271702914112077083002757890424816898709901606370281354695469714646925781569563136108199505826688195186974158500133951781571117947818075879683805080404126167998976586226712907571261689749952881992857919088990003789893893505930907583585002431609970729986091782165993630312299979420538003857403274731076227871507093368368393624684156396971311232016760737773173142532030236268541544984921539031786537669045496085085894326508186420520627580220985734134138162956981860572911128509171518083048658100021035081944156385350490714432611021948340130518102286287567897753141955040464420026177203625156471740629275709431348035325061119475127261949930487924790956366361116418247229252631918194474511834497982923521225321162050962785426292123034846717715692184677231789569701696623563853715075932998943785508625414396801357377097564048625510051654096728064366205659123505862853079713125336784381260477101760019085595837803774222588908906836007261550353800663015721950415537791896476897865802048844772291807325743442953400010572887189040880512334033642364362935704202259282187115733091458166921732316681518120946537356516468487683918511889655156788310771588956683243444271889132202719738850947712178560027374894025789001337059117077121009146844902187220588891428331269316318497358521848184757137986731815338579016838078640012589278436186667299756146776790113226289583214471176083170586335033765584240235826718968473902662021062187193214207337870501316036754952171515263644562957355063025315031929791903722663668541850189311182590758813545949849263642854876879283702562888344984107697506530737378659109629776945947815045597389909386459131977834147201379424985104387749861639916093738424847664418795829476029393026572619491336017646749956961985701431699816614972821393445245185788099689169264487750869680980455620689944745417636782254201673191707710962053162060784366765977264289562287828828250828468817590840940098069874450571927292010565168840508200783568002362110968750046395208786584440883599450922160158223441178705527551753076319685473633243702109649384959161029175346719840050267664956927001596258514691727769367546550350280451026464588387469085674315125257267316541053361848521994020997548722028258089246294547718950399012598502561520050018669371142038416522500549855483334180020577173908601919848038800191389486107822368565617391393531976030669870985609481499967061861496204858364902652161605720539257515569828113537031753929484733548454884613440316850924888214738748348033120595982371274201960153014668654019892505340071266042)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [279289021235262444668558375,6277847114383798770151428075780473618039507996978736700460,309522350085040771729628206,301050276284162521898818612,2466253429278373500602956258514,3119763651097492908270991449299,309521760077504764539870430,231611678281133373473345090740710548450585648791039847182699107689065599638821,2535602259293131190792571591980,3451282950837446812338110198315372675105874938519164496843963271912800,8276074915343749957855447611546978,233954512971094263882655052930997034339,461828554846766162560097638,1747775317402283200554601264791981019766123,309521759915375181712629101,6459065545366626430571023557365083772262751634987907321074836967720801084267884285051033457307941941740182898,301050571432061099081244019,301049538324314381729176948,29856974723799454220641849069542774,3644650234838854613822638235000,3644650234838854561046080101754,3109815400085126236027799641468,8544962683097330852626505410774753843779334116452427596070605616417622872119664779717789568474510,3050387024349236269293706845584,28272990841080372240272997734507475497700386870334740133348687663300779409,28272909938199288905211079775986317639206919243573326637167514896684719507,6238952393000107307910565493545690242208130203898568725029995350046180348622531966134795586540904904806047128,3783299521305122741461758975387,17039772999334722879350224727990971728993459612,15701080468230212646199895975885553685433949597,2436534410725430145571917634974,10304583293725074879822016734469535,295010370147117773816503713,4209143639198070324807473798562,421299992196062092769436160956988149884533736995850740659498425763,191031531319292801675959716,270822702007711306288635301,231612120100745945193493301391316314492819901745558114736297458822958212357543,3109849250008075445639591140776,2080014525801965701904715870424972638723499,3451286245060829936956251398260167733989033693021166126296639086697902,2822606057120726298712267988399,696982703330798934589404045295049543490992,1897362863067482330909131562796046355773166961696027394448124401696837706715372977,5405890605951032524221314934697039629551604671169798436740443194662322,5459810499285333803810648964871078890898878960014879581702650415160755,5500250419286059763502649487501608340235956886170948130784329088277940,5244130925948128685453312844174921848836404014156812692213844790910389,5298050819282429965042646874348961110183678303001893837176052011408822,5351970712616731244631980904523000368204330382324717291778235974163895,43732916136207613335426231476055986638337080427400288974684119162579492280,1897362863067482330909131562796047817453210256845646574835074609968658375256448441,45168479376340050603212660695409607927127078136454621089731622744946318778,231611677620542276722306098974127198564752199135825559969756762412396103769531,1434200657205814451027553148546608013327940067990043945585439877417466193795224883611107007932,1897362863067482330909131562796047817988493482472025183018869873256911336600968637,24832375217332960320428179860216637944942811435641442611550497630796336307999651077566,1385311793773786784957110452024782937192964657800244570325710736666346836047941328975880723904,6239019592997984034583568518174230538556320189457435855259213873540992969433695910857759625366312540939951553,127329866336246294567383906405787334639252621165710170985631349246961344272535878407167426,15543196574248815254807605762425286584512535619878067969326158337232363865596322061764,20528215261982803525615111791058373,56377825827973983313351,3367337155829698736953710190026,6204248415942034199467971308084510468464673863021646912974,757354542961543426856211237646098673022857013782289872,227304768017763045266857425,117296033371223016865958704832009554993493043912153,28272909865788852138953384876761821501771219804526892997409748431386975709,231611678213667685819657575038877437770662078734493413211237702508645415034337,14848506667860637198618251117600229,285334240449001960394366438,15543196574248815254807605762425211751974727160535859158740248780029109162744257584615,28558900526089675608296524681813481,104449767071071916719639607850277194949457619880009564799474570552632376892423915025981132847326633450,2416686261453242200233012403697,19878583880573357099700322149080567,20609433975253198186524934483353081,2436557382677474330519436303866,1176138163659384336539833997884397649305085,1897362867926365682234634830177603594444108707927377791976974386448899567531236862,28272909865788852138953385607958693186808018444979479478553009044969135615]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6025408149164472693777724894656775698665081245108933759779513402294261428259871879319315735537391309289503131911028370153272774100935020168960675597577878757019947523582384751250080219417656034717839366659392388107895294772786145294686168977031305095470281556016480603381558242813947155072479056790729179776096798906341973560596401739725208279675850333693758705289841556299235702205568681075227221343723364008961368856668097477156074831125262435052629282129921373038048958461644888825010712858272996516983566589004690911997651535049756845271589430744002502330684741432406864711171338151699800935564714723658091006276755728359402176698602103735763960566364464242515466077084109512373558046733617175775676292933656162097095932335090575101588252712294829230311821725649614460705555668483096778401822607732771249892436224288056536114791292811966990993317944372300539410378063992838980017501911799306750625827043222008067395019005626707846036082890284834485134741751533796208224300084574504075432541580281182211275192162794543828903951891056051333383395584470804388489808935030270392400808631255623842635924149862894970032883492768235657209553093216056348643163847114631434295711509402912805824996335194882351311630289803258160693634518207536478756678814971564597990250721497951667246397324450188165512436329173982720191874605699234907348861308319877195076863341767298793666831277301206016101900807992071420790934865104530358816923214537333369469805881823890052126292607666128012008989764076940104481807011217746990971661707294517482059064468421228515839319968177598057406932078082072509528882026017387828661635003613674723764597220597043310920103017194182210037156170806152709211813731702607861986537239653609117882175662711342263414884728309501539045892519532412991232456126918660377344217962273928440658380177133617670727075472565761398006580869798823529670829498579187257713800116411422855427645667565191107565159386806559107484393413097292736798850986189847159539019555703345216926103152657184570303830740083455539978513013546388937069359935006501445022134079631263539344353875914544632334716552713008983041938917785332210152629539986093845249115658572771814955626914372119844030030569161512863101177983633330027264720877225638619653838333885999597281185927542782918122621511752620344442937949645368240509184471791673821774827750410235802239873759906369986904404324940659101177486209373113278234451774802481800635846278328288780270853016089173511264152606857558510968147938015303408808271943133129850419843692344868815399534513714392353646668850190246516647264681991667796820009425996294088520380209259568071721898546274654583833270352467224715031014545952009697035060900476338779309861078506489538312256515873570405247849877827657742604413517868378973401815188395122771502056700457261514188820822141012466861808617522963768970771317849319318283556296129924982926668694414881562855951718324377952942855776340503652166528258768937190517369539134679321921622799371803929348927417019164444374419672864371389404007055634020768254384012328458751865904300596484871025307221963637813742111927994907678178012341477517136586347793406235095510121214553763818941616893236120160616450341962987463167805469290401630)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10304583293723303614053386203897346,2139382855178700727314318269973,33059159596418252840471,15543196574248815254807605762425286585244223091625246271822045952742259339586141626030,7700179565895803602597160531975787409164541011238652616369,297429254335577019732663986,421299188604293654661967031872175912144527705540303451299804782271,421299590461404361947966988046915024433585815932129354695840800463,2466273990020326920764349259476,15543196574248815254807605762425286588897575771538930016114710391604059218218865336021,19960198792695831695346800077250262,1822460534305670535827316448983,664292329748109851069134687919590429302500,2466271563903627561578576093038,2466271563903627561579649998703,5709682289068607466861098061079554309782970320,421299992196059115690779334760362733410686980206960286295988805623,31732093114755835895800,2139382855178808820302982193145,2386991416988733892787251748859,1897366488086341917297277021401116063432963110960663237594987086100619031657488383]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 58894465337899801256182278571400528829679015582132730042368757138469988688002327915133796638451710546789247484869276039558408908109008270508478435943497173522975675307344379735725999922680056144012123572944512201040307458813554326404583840775062120110139603170414173287891838493530266974966763101521036838579166755805722416932904034886219893812224446422430670725946092220719678051321327245666040757052578117540646120312363118207855528774301157770142979525546375233063362888219456032308734434635515052856441290997423232668922441389392295132959498199018936079207553004035121274524037307290141668361473991394264410391003810234237925408341224283447870158082204685449807639782700793282533460609505300598009479265644984870970507358762956794870275487888586814623778102223242096666060922616716093940167342978557814662297190772906764700255262061762071702756183830804496561065919892470689892251750834586748905384222392949322105260809160661609077066883209482684823413196269912877842348682805736561572550481351751186761147856490096860402495850512338497679062166420296836682529959128579196351811195516524636193100223528079456745093084535119984014606534034139555417022882750740413860040328246436882810030005385550577298828070949486668726118747303919438568822716008210492974753564733104885259005619803015844982030055744866543011406625481710632613723523971037428506479250283017062425585070295077229460861517527662995551688127520602553709681312035181218003229254405890788704100614528419331910801038490106537781271681414450753817154768207410973301637316817664441381914728507460022690024233381987376799599596706586325098589008245408220649321357108996909078710028787938853848321227128267386257731944199686052356214893807693454371543228285420183587169348854402671426970422402222950154629632831312140407127051671270918863897302182172179028805361966903223256354856684097099227746329074051016745016094781524781001753834212270889248850094044465001652030185288283761490643390519598650421357988484034222009855072370783553510917919235533603317638468843970650102221636554372978319884149861882385297691947342973483526324708121285440213160880554347762990971231594210675320384357546684359621921891269971193545245882310242533299198856743195218983669515798734574588937037947035522068955558115322664594526652455524393174780945825699974506366792508044099921458421478926567608463147868402277479931944710547244151599347995435289685954826060921204487953733154942986727644283845399813177928297603201001818045938325319120162895639546222285844456440459246176071213653739831034277778454265344364369073217968835163404626344486439155124715503522654993899583734607831517315129137509992789020536810088088047615529684102717359937075515006971635891968728664897179366503643500933415603822642570874169471308870399790396716905427465646452279633711534919538454687977642521854774571444056741023028063463185012798352065338092446186)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51428221703619034056722398988172127538958711104111794440806404,411052931922660649335398405,1897362867263798036234151629321078356445521303124218961368381223255263768740798474,3451282942601178239618333159462362660363008225126314223173311908454412,23041778053986333115929757148323853,231611677620542276722306098974127867597991207322649875448588831828168663801878,162184315222353895374032518914072780823,1822468996195931855299094814744,28272909946423798143470862918894784098696957283248336677773004692104585242,18255842529252478087832706872778780,149552754534597584625291024229341831200,2129479336930903436314551296049,2466234084398918037122417467452,6239019592997984034583568518174230538556320146670500887052740213525909022025636764475794778827140415191457857,3451292827882920487938031312048316776666617136723192853149482272858179,127329866336246294567383906405787604406365242417557485108262098642688458000973952404627531,513810151120622790387408973,27156904261108635738191,3853654165941732395281536817672220914719882543022373539249773135395993335208698778688314029356554602110443510847458451541,29856974723800339790458168908750937,31879288760580645822560,421299188604392429519375222280450518816323484567079703579779309668,1385311793773786784957110452024782937192952684813456135345248930999635330315249934425259188327,51428270743479264768440528261113423525558648035887414567149676,3977013432592048615103963135084999203848836016775148095241951851454573,3763492480381300654490329718897,231611677620542276722330660814266049098336891192834540760633482926622367457395,31436566948994058133622,7847227311589988588559866300362485195891549600132297793658,2297839180797813474023931682939,231611677620542276722330660813169922870338049390183881051087212009283400933504,9024387426292149115675112204876121785485342576423749034114,309521760167585556402053255,301050276284162520556806281,696981374102595161235836397127579852611722,3451282953448917383483591578274271024696861344447830935770313918423184,1822452069758609631605758140568,297428959638095574791594137,33059303885337755951269,3763492480381408787072150282413,653316737379972075760739856509155318384317673623928961052962857135,3451282950636898414653093926945574225081695596264657883841358839324848,421300393930549212274179016934100197428022310919646294786412814516,2297839181240535331790813044920,421300393930426491443104759023307598826675844104512297076310057151,304675872592813963555414209,421300393930525267031352987421353286772169203701830938673789444295,3451292827079230918150948620295256626801357710967356729116811624096042,3773344007291898349834795393328,1897362863067509294147410797724623003348435132493250998574923656350680682515571025,231611677620545568133228857144118929722337609787489904051587475647849504350546,231611678132824047721984790161283176015797959331842370533989848733438882783573,36749301304219057398102,307092691520710050530140504,3050424501049752415786249101657,307092691520710045159006554,421299188408244972909954463167288023976751122425793328335635259741,28272909865789253922513288225600455288371290257261951176929292581587558750,28272909865788852138953383780814037582126474666714320590006497995165442403,70000501406144606382332622929298709581404655738333439959437856934446343555683329996781661583857066376,421299188604407395296141490726332924519296308780987910640064438738,2495988169475610759320638726611,1897362868368670573838328264025539801483035284423450065930272704293479953231421931,231612230528677612377936002287763280973321298458589576727827116114623645786609,2831217935271476087941829090266533215623206294230946806551155669119739581382435324,761590868286145932995318465905295815344324974101598356132277820206471223827399197877515165281948610535935]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 452777197761628953233890513378443835065251529278637328135505848589486718276380805431001524897462516883332872464573666565714272340802781257323130736682414945408188055161810506275877310899492933553751232504174129825253492613377814453715656280872564843266046125704900943977334000117181904255679368937039009378879347501077954628931597595346026421540384199294744718048854625343602612041376738917982946558085382105579797867419296342583679396738181328841069193427925590888628505134913767833241148551019572479551714189113938471525875125738175193514995166057088452205455285597432950537635039630655837193571061276427641221344486423182490505773418073513118700607347115496668145276335363788221080133440148482586398596235840536472607962872399521564254846201975217178507224772137485350882548152807062639577355071841495378927723107188338784006622963426188495984846525967468255154804273783392815737452405829252024621332531911849879823501519141216024330684395997462647121623406549320286684014948008587971576326859296231575760444315658838137860358843752747157210523488743383034983652535787842733577337082008652572162242076346528491180147139609770105779206089473990607890294060117898634345011997714268883288382635165567826943735538704047697389437357897872345068558058417631733959754820952832111219626670839301946627271216563570323406071428946740760628765127534328364038752402613201163687966163324237612596213306633417423425776537706795017315557222857936088330505742123691880900662010039292428059751159646833814738244785272482326164549590422277325547922873066156960412250865027242197765804118060557569949531333207465205098504165162606261651466194963609291469349130883329805258944514762115761585534319218182883492842370878141327321580764906721950685472205768458588644299203893746189231868358293035048047410745565040633171524887956685587606155274939575950455171772618974055229207132391046683840188060499322814804117731479638618207595231560870685256693420519984598180900465338956836475427588190110423137644065496884828249983486252801699860849586882671765121701112830047490259372689983261664690224035006337024502933777349528208726812451570654558188146335782431438715212482226832320913107406694108573029583977880544020943983466940426691124611195847599367235777535173629819597885706677082736327741668475147098273696912748880126204533682497923509761834853753555009322616785129709202152396302327925859236395322433764188167445728402901160010192782547307049065839198927651486540472440617398090912086919673191671235076993226606149883933202055752804539909513209335181262591792062597934083585318430292940428651425412983424204153700382827830885399466193192097530688460451201962201832067402440946235765040892988610000281559809657811422888193359038241319432479459766729269268216369415411629634447939714418307990183244726519214406113135433864433717915939818153677256864096683900240175656047851290054018790990940907601716570779436333548161721509623803676411124338286917679113080961336011103421175696390043252161768989707018369070460622662040530407193993056923917839365386132429872505012871088727860723348196974013497507677186527759480546397)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [252571818856393613757007678943158772236,28558900523671824005078462306886162,939963325915015088207661197750950611470280885160518189,15543233682001649858349948871492710834015556355891450207494082675875232264587559477869,421299187329245390578409782282093588263770328664469304438791512694,2139382854588404916952391393911,1897367392822467023724358993102137552935791323097543557413900620717649101534962296,31436548934595548848784,3356908318118074414687947330619841042828372670815393814045967608488626,18094048757777163173572500498162467,85080734083956028483959120701151847211,30992789678531565876379096182629165,3451282942601178239618333159440579935851876556456273380456368708690735,1897362867485166161609134647317501301322745640861153234883163510944941933975216961,51428123584977322351110012208967459548965795606663933786497910,252571494337902819915676777259990655876,37486918606071883735942,4107749086650344328,4107678717906166666,307089590593983898610049931,421299188530832643557812557079915611543832069575979646621724877710,421299188653333511238835442804360963653381313382240925533913129872,1897362867485179641582468222637398635320965443381535146439006915449209218975835031,270824916932271175287972761,257528356446190115055903642,257528208872217734170649499,421299187329245390578409771390399066194468595370407322922620199836,297422760919513692418057121,37783526016212301489059,6277847101230194831192507689573601948791063068220786123684,28272909934906070005495667317496107614941441752122432531443847712998335398,421299188310168251449890829921530295306436945526189999180812821416,51428221703607707419033084490556048981505159910709460963599273,51428221703620860933769062616819882144999606457886364356486058,51428221703616476428857069908065271090501457608827396558857131,51428221703618668681313066262442576617750532033356880457671596,35126762546024131371949,31731696813386354172846,305885979562621037255631791,309522645665370691153437616,27747164064665387049905,301049538270257989645083570,221258367852090647583957939,259946060457416992473523124,1257880076069948437562737533877,2812717047605735539791866274742,3451282950636505997019044011169441095664160490527795862348628715545527,1257898212318317783456016442298,231611678132822402217427468955241021008495136011734249970971564316399758123963,3451282942601178239618332847230148485894576897661566843128601709028284,10385831759876785952599403114963901,10304702158946406058651975116923838,28272909928323248012937596455234762697240961832500289223025987823720113087,10385831759877228674463770556146624,257528946796050270118880193,165508440006055502898292060618570376130,253908023169185266345754480522927449027,28272909865788852138953381222427718212645411050128158476485326196580459460,28272909865789253922513287859912797409247032534775900425865314223680037830,169105443575901707148084771975681510845907066310496419810727043443968399177682510265131975,470416768303434130283390724813503529628891911879419166315314508045918100588123761100984504086371198766783130761372616,258612039246023669090721070527529253151055721163456544337650100657550132207478028977301200945036783922726347139427689183282602953,51428123599955156684303290659088236714819922996798715635606474,421299188138441949367666920799277475045731822004000882039611892684,1257898212762012445133373875150,51428123453277025217091037875907509873861987431523668017980367,92968636646836758175247438522789337315504553119398664167408388839057749142188072212428381009440089041,81853548186593037870064481060550849173017295070166,3451292827079255438079602474516990360353792112287074448241110008374231,297428516934256595875505112,3451282953047575200256771736697588432670217954464279272601052406260700,3653494072586240937567958954040763635765190283704661225468708528464861,309522645665370678268044256,28272909951365736040503474067026644440434425512708546098644388439579861987,231611677620545568133228857144118929755007375873589279680446155066221209232359,231611678281067552889317731434276780786899143402784929256635629181280340321257,307100217990371337154733035,3783299521305032704646066971629,29856974740725743986920746115441647,127329866336246294567383906405787604406364146068262142590327489527396701636766021904966640,307093723817714255209833457,73922288966955460592808677537860260453668908866459042402477047,297428074212398826846364665,421299188310153285673124561475648457609977898551162859437920527358,2466241344743156344319678129151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1078349160361262613915860951457350673555783907818986093594534240243757293054779410298222127341108026650449470928231115706410449879708463186069888568881259818536738608069415551826460988933301498265789075733668780452708181708517946583297765111942215004950600852741805981556751259570030163495059203013851337534295516010883802720731424377766331242156343572155835174368642573255374022350068956199453874124214212958531438328410543502854482390211399131304990691187661531899476192331995362325566787019400692638635752447825902742985576178958481401899321384848205126373571151111584420403215914408406413499211916957534185902240563227763379611806407078531838893438936960283994639663826784826359462454272504626228521554132970220598170351931896171312895998367711267771393123150544073957541298992190053179397823540640019060181476997258542979403409607181732385161664723233958551700028582534719260774608880236126378336165368200898381946608377305849560788553013404302862946478080196558929937536378742389230238143935782787197531170113066858436997451597802904313275427943662573100722770897698331584972923337646714336593730945815926229880851929362401952049262219673758579121011236509485951441080514925425392314166698680288041818014128471324582046749438210384455535780388746101700622112107296824070762048337953126147003222855943361644529976584710192142630992899407407912708398383624814225472381926636506485329105274051367811350235144608639917012981077749280363583632833092584570079464143718528855092616567105841160442092545149069827702984535821573600360035990131655882325531005163645920182089798081616068093153936128482372824393777706095860873378169031532971512441024583442074037009121985110803302339873554139844072386717698659697970849274195125462705551135181895375120853710487781447749324646424524083891568292093861881776660910612555213791164998672982077621208198310083012451741818719093250842638071643673307026394878660436622100697720503712293673393242264670364651883903510566803605909630029601760907684394356312174402345109390606049047365825226735641267407072109477672485559978935886657483386480985739075525405419751740676837004876486569364934622250705055341077007789573856292756225274219957885047344717834640445195548736891578689689269452041476213284552079624058514072105148414336274039462201437046201805446037353686201620044395874605536339830418532588494826184523887100857953912176766831205172600085058232305830472179332813162032031666504809464129038990914706510983297773877188480595305759771318505689150400024707510722059492920580593256808744119572954428192903437632573303428674248533289199769697720537903110064931755314032757504831078983804366144758551382450768889101078740575861285228184114052404850665159081584165202722745451431482916355323337547494490978484125283089797784469876183714599718890474817020016023312044491709124731959643783267185040229840659434391879309229261601259455750189014791076056767139533164077255654965184487862310698496795959683337455897892353445656591887486806613607394691358324679929668077804111525256574305448104580996774430317988958179099465435001189432943213149919433021169444049248909219079107716122839843431500992715719789128207153227562006545069030508617921)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [50021831958247182521483084908067298841430492462081094416508092,3451282942601178239618332981067290107778393207917173103820814882350316,9343050673605217109264567979403348824337679015213107717366,3451282942601178239618332936454910674975676894014908571086275287622919,309522645611318701143827789,51428270743472322635663206472251896589392101797144561982547278,217632328136715380398171472,421300393930426491443104764477130876858284007219862692985570239865,421299187329245390578409771390398985094552839819316146193971455356,37488107697127641097603,28272977359459925894539372015852231011024441449292545216710229160505550332,15543233682001649858349948871492710836207808811887804584799609917865998978976544892413,15543233682001649858349948871492710833650002518815076822602083440514458954709089560063]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 61713635411773510919688301555876404122548668288668088085298341715407061276111870350159521996775125069336611216439488619077734842733021450364812546433611511813681427647322759989493621173332427939170874561912118695355073560009575820498624293232059229697997097085846977286973748910485383250939186435161710856714592433792100638431450244640722026938794981778197936354044060212415263584674055682415648179395979224471674487422106788572273181396915091137215031167391745572339934795282344511492541198074979829968272443559794441503615420285657546573358870879288444696293732365048107574573464043353965078659197914504318356498425179241607039201842307290053233739414810003510276504054524783212189627243754807115123397279469473858269968414179561997860443632534455535505596372542305181709757799755320034061574215649402773216116855194336297770224634837012777847912229121759625699431320071822278687906096242440391017552133652080453118819698905871261656640793248438611910981801630392326982869477905536988920443063025332243901122406809410637921897237869305486152067524362375532164734658692778060110647720956764659459467783894733509183374842901114505151720694116555215132389006556435945360337597579098268979852633181408191614421853141049112536591022479238667730087221323042293327684351078814558581987493987708516710595650334062855843671197235223204422432283510159644964572223279002850490650313675055667096085118210153340551401635068861857536944263069565144420164795220159114010825049560299948540289888878531527797755739803508089811976200045054918776406610010005193415063460831333620593465571354933988127455223973678004083859099603705852861702583901388224273232433370529759041865394199344073257244887465106899977172916241322557392885348343436759160796365660277822100278985827823317979323414699277764936764272699783669746973793425634745144950385083020897634165194611077241406725328743564981183477678296639061413973715438071519930606110008791838682470213337130179602193784218889591283298219211948777139653996373531889319669477760051271822476551904369355670911407267988117906538394690604270813083985987047835644267133502954548349384801979629284103787066349399390507137351521808315998951360676877079790385097363957508479005271182984103253394486212898602667790665253783609195646899102466978374246053677994120650388016754817942762836413522615763660778495272118619214805031476794206726063405054217570772016420519611745722177657263742298894821508634173089194731875124361368951669098386047628456542508043202571451512744042381409633276811910879062361488128110040060326152198838058729366061535326341666749601834324473954712834232909317637271509620470024659049134549131155347618089229893095083354983233870865655650795761475555578097016633143316763698818498881629894703884947855983005261551717165384240608940712745027590807126987420364203209866200799659008)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51428270743460265068738373905186008072202595574505523477653035,1897367392491075349426751704943005470630733635922304522151727070743989205311858232,290164629966060217620407865,290167730046105242083796538,15543196574248815254807605762425244678511248299348406077920836122916666921344934553147,309522350427358332196890173,3109852884902137712962876286526,9024387426292149115675112204876121785485072290073067562562,51428221703615014927219739005147027775868201911691791702074955,696982702600533162113296851814684260574797,28272950399510044867811059368330677888500491620604230268170140833719166635,1897362867263798037879656186642284398288269159213452190555888355851496761194358447,6277847101230105617320683172202089122184219715795644491533,1897367392491115799220181116974248062741601330118337749410415485661536575426570001,25477222246514202538200337923614486,3109856504005696963595315095320,1897367392490414755030955831184677146806766118697724974858787533405919269280982820,207957673385571110534653733,386678484971155386122324026369833536860149252449899724414581198023084091359199505502651084659961376602611869107005238,10142205174656370341023099225155384,421299188432654153354147441746935713741830729091809019427690555214,577178715886418113692707796806582042568527,3451291181574673605940814596923966875363878549135672104924603875239760,51428123564025234878334188639024846918082195098390587104995162,295005647204103772118820699,30911600540405596837377003892942685,166173459780896683451999504693614684003,227305210955793596410341238,421299188432654153354147441754911893042672416893851245952180856696,124962361269813437712507572271389976446,222469359995307095705200511,670544266744570166231568545764309686233581110657066880,1043088755103120302890727265625614274880346972373502524941335491661826569208290736243869656975,421299188432654153354147441746936119419770848623019924645473069029,573443560706675443987920282118076572859116791401822345983956143198153095010870194975959802781933780248574,309521759861241826231232511]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 751987831185673641367685225366790488171361087447938951639998506907641701892611751155864464884244963273094474072544430613293530820184360942266298365699485893364404829754390953011843054804381938242346203022447093291165769112078150562884262072899361231148199872571388314180738909698588332241894729452860771371564923699966853265513630397281626471138200514970579878538676010342394133633891201618263393576532374152995400037773469929956005192044662714770715670646729111275836977043779437314489587585840048964571981987693246837667329319755721411483604512132986719582322201552136420273994213736805302437250685834710633188810399667838929189414257078542295657407120172708760358423523147303070259437485130213559622564709576238863944161072532741748313794533157420896290757444915312708891736212506322632444724325527467003328869436499076041180535136543833111776074539097483281150430693754122055672319826232676418045624792609816180693406504473687505520904282211143066047170588747061960677002280584836462834119048860814295101771087168317161627370452872948580226557528535033098920113277205466182097306415851216445170610272454357817015587290092962424981900033270456649954186051975558557132261812533127619100413962765005767270225057742479458822107245332537629159222445360404175357629126951532880722339475383730178304417384135942923492589885722802567741857513177086375376630896591616117315827513157717068191843709057283163324327053440111059303997798335648201984675356978635505790354356743108779523670544213980325687286699801050552273640627434268541687047983232904023517448136112204297688000846385029694936291856132633025145711849452024249645788146693807123889167850626865649910174586492107676956222958844263701827465511273381405805849808125164771877078130350280222125801945165020307365451588298223795187328869747220307565651297695710649756225602242087248526674921531605160374643289696680274447077281846687396377718474247024672463224262453902031852148482998822654504589377348202380265880044431547673507316244393448140815544275790916110860227247883209480397284339587284481565075171993068913861449973472913165084142661356056777871976388398535138981288171143115741913258393649399135157870964840334124446990091928342204241433452822614794368991712285144548814664037196110291993968664058516184176615782920617922564171274265415183772959823375037304347112454721877359152833568925370887054213675455821576874233366480564972684110083258245796779482038453428537130398945945596244907893067175607266026398451123083221193078567042654204938046957526307840571074622069996555082882082060213686164665093764112279137349508669830833768366297549092408737796196167583308612320437479194653065027456923239913858803755366034482971416671412218435039115004684055297632238937889451704297866326058153725176617340786958683302211617779644991869458350340979470890310443892248482710777851358997180120796589053584977206961959729597862177096771890650764303863440294062417051315184476810258818269300)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [70455412472758985807693058785398695948,309521760131525973862295566,30911660040108546434440618560202767,2416686261748444148607893678096,2297893584083135722607916263442,290167877674017455007475739,37488107697127641098269,231611678281103754391313309031951758994405928036916016099482489248538461907020,81756933848534357692519516704634185808,951961515759866722821257685573913884971699374769232495524927025423738196904339754051151010307480473512019,3451282951439435568744802058348150111344455196314487591930744349304918,270824768565526694137342072,2069125490060475883376072430736828223793356,1897362863067482330909131562796041970911432152122256560198984327008581051832477902,256318838583119953401784530,270825949643542774012487892,116930836324265823349654460733991725008458965887193,301050276284162519481886938,2525695110135119783458046683355,1238062155109366094078000539935,24340010752750362510993420037794083,257528356446190116398082341,421299187329245390578454427333950527353509346276013496270869932350,307093724232047619951339875,301049538378357579942177132,6277847101230105617320682847584496629262411136480201058778,421300394028676817375247962895857294085103378879192532976241912283,25556955328969462736430255114955228,84415146451135746683986877026793564637,5780189955033565263134220572355666037897679447159542002693996398856053500049873387672787169547257471696808430,46773717399172955288674976969242430185918438910457,2416739461273719729719708133882,5729674925130861509392262377045390160884325861469922825670466105190911]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 769251109978880108412125641369876003131371788772786888080966778472648343574355616881115527487539439760122664144582806914260122762250348389235858619010678676690843931430462402235537996760165156183988347554779014972188444629946289411077317416030738620987610449860220546186816122666695951783354142358711278373223267405488925770173973634109961441486387691439868406827138617718085473977224738633881961239809632902337893324013012095722903650122855785749920505848987500724181516246739933031578815145051666025106980636932194601646900076952866085584506011866842931741564505768960989626550492704114427962375435246217224574501841856995000805852112668317656407444306711725153699170782622532694899438769955511132534014038083295563352378238921170246973690788403715983745228324774847117322664582934047980964259898927567581600099136746581517142655882491944929485217218917369469481871322001089338110098798567090824714466960415199018971092214754663298681426073809864539743406968292341746479237908225732767852749378358631137022806174787893634934627330910612614604186038792152924521147418180713869835873266429154609320271395134338280102400944146236281359482412652849310976924869347175295656920540479987725341781334802524455616384670896322317840636804935640440349871346745622310972741254555822561642443643617319356054632153497996326891672781729918136585887113352614483594422919274426707584082004352567892149070288657108317583685926924841136815031589480381707554335928270478276962266659068305439595054853171856314199760107985153299310561848361318716582528017278832687114263583198109473408214596598664493724679816377599909131484794542094342182189682478763768517378158616891311265072736064404715007826144458316734124531885345427172134300209255038463325226140718745794438792205816215601979371226885655635698157463822877719925655793811301468537589767445471611018671423754136299353412555655207748105118342147119573402081565134714542576412473831731834739023601825689832802704682363572528921856493512458986094318059993864369283625740107343154626617634236479881845905762690244988453716378442191779350303453050211358489991098698865027401267728925742451853257324769662255171940961973535079077685390794213793626878712082683383254473840679678845994715579583951609160755300157213894592081868848153480468035075904253840646767276299846073866614460098519459797120755446144784120043994947303593016348370877858490302653358418426939625619663390641945362509513434602886691180327397708654181938468693636011639134138748212845856015737769243503438245309177457185022499789165782530868599955991221524963684512895359267455964550730668656409816644782167198579084918892393437284733816741511909644740499320090581469684547691179433470921856897889140509182394955849951694637475854139284459986399475901806660625608405660783887907405636309259417717105452392185522566514728857386950349114114909447487280014766810651218078931648441134304182157413536030595837829154793413394816292204956871799473608)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [15543241093599986743805645706134749273694098408203443192809345711954466843374352509464,17039478995369703277633757246130580112525830682,100622078302701645851987728952821357560089573155237158713433795965309584055423940631058461737187748404,1257883703437594990024479648438,29856974723800339592255804840258231,70000334299933334344716332325066783488240305180114876184153250371154127046844348540656097588618144489,6277847118768303682144136830391531751229957244855937575934,3783299521305122770053356268543]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 208682476513556332829940130424567120942309627133034370616314769014239228698367382639478282951415375594372272159488594957369001610431928246058978722204653007209826946267511352384998443693920902355079844572904081849249285112371949450016410615021210356247737032778583268427406493016521993757610143096024989035420293869996160481789889459999647323968133856695016075964451394242454128529078951698143186312657837423272758328083532604054611906749005841545747167800334273002835593919781706115888685870301347915508541221593611410408286906887425984152680844872993260288732228060526811856468237507692965872545259322110493743844873887413178141069970218431068870825738621291972831570611873626818761803896645609355101817401283183622569443318402398697083577038868328270958051876596196474699245889435458184725125861865256409466063339464486050283354603084934743300779013072593169764574464084307104522430195948832029168191053279222224903723516673522003901968053344021213870700079154781990071639948724635588051059216228738607283966547147672709693439466493194575331404787006085931990098763804428098996435809555895469628359506250169701126439791336397046119046483221334950417517966125468586304865737783289499063904667754821901953099355990778988028236872706779374226449848299643161072370675933890363418371901645573780608506982681348362228031857592044662409697589723904059892295297999254931354234614534334505880627995600118427238146553801452079312436936130644895979586283495522917708159674571768524430056476806555975814344850489511704320295913304241717657773370978301229756365298188446745403493705684381966650483648600944645936850648697280486889547589690486948183624437725301585240578679489370590549540607961897833218733413163436276468961571836577578809486527523678067715730488667560202245487539951596023307918174019613005520954247037580117456040517003192817535596107205109891786428237264754201439799074684463815093298663566573932659943405651731772716221572604228689314556345174957064824708296445771260805698620370651207022072524142133535658459402456541824790224053495306108819720376663506794301000280862168716213629125431935229393349956796396589295483302204912751437970861830311545904715323251937088273725196409795447597734542745677051891144358928549772061537080799707020311918234747949758645618301550933189995102830217637451544244481130734045855485034747401392477565575706201536422733597623022114862334678816125282634630743665836694512915950813968058841132660204732315148180144539146791088596868378075895255791853341399383940456346132469444484691348262417526423297300150522170166519711809105229674519913368058525294969708904055031483088949157392283693220293346937733643298683297293805818696063585511585747399650657873152890424612012225488082269445007924975201235581491732262233488862914865881549506768)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3783299521305122776650426035200,2080014525801965701908995551081076813114370,5709682303027043301730011855023843929941486597,1306838495002627783661404677102453683694600,309522350517465499452091418,766338757474378127114341167918029372608382066687388760,2139382855178916906694038695001,3819448341754457180,261154690966963866065611869,301058836564314606005333088,307093723817687866930768993,3179184781838330948760569818210,51428270743460265068738373905186067505413739468905010382679139,696981373615817341632513648589788972854372,270822702007711314342685797,213349856354515998466567698872810679405,85080734143383199721626390246577941615,29856974723799454148540266781781105,256315592190391944733568114,19797890041791246993900453969013875,28558900509164714061609924083756153,2971186667128732985183248460923,2466271569954772120498770586748,3451282942601178239618332668764291880427094560740147810557133478341761,301050276248127125394173058,166173459780907564964967657078699666567,4103816290599479792122311665905450514641464464,37783417923224175553732,2822658050524411645568606907624,27585225986601521151314490605481212,11330118039871142568258698216624791912475995391,696981373615817339209939120385329359105321,85080734143383199721572292067951684906,6277847101230105617320683091072447067370741399665968590205,379621450331966111025311105,3451282953047378942051952654700774342571094625137696255622109669010819,33502710378242754948487,51428221703616476428857069908065231460690735483891967369063816,3109858921119466405711731142025,276871021986040802896424332,28272909865788852138956379493928961072903230985684315888354930457417002383,6277847101230105617320682847584496620407865890307023220123,277154422952923298767151708064971566526,10385831774383895787981550281207232,6277847101230105617320682847554714732841659500584109321687,308312242935166704253447640,6277847101230105617320683821239192798830876661762987634141,2525698735879272693659459169758,6277847101230105617320682847554749791690428324830175800815,6277862087834920456541075649316419861261737225446666513919]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 255474276343964678635687316372396758039577243809690163525357438870238903990463929449519819241199502329830316065604760962978922411142935399194188418183217061487081398676086504487822969049285852129127612134414307518732554905732054185106768185594640507698342337725715534630398066220838315076185853148959496102024586773419408640619019061442694344599344119665744081660466161033682956572922678547034917763245648467521717272941859376243031588336388166814343179579064006970682310408334135066084559429256487437755654874588416633469465018682352934036994350852106843096117226895281369699004477315443673740851618319202243865895949662003436784996009732831924174195580880406455916764878509276405398897951538305788377400907150434434030129758510335086977038840363553839637521093641530698307112176525882884866868368731291122099363070498618624312571949733459810385923089381072008619654976412149791840274750540195930285952067717090442198211774192432441586513317511619496278625135666322692520048250588504964456914158297601938872677613125378446314820052215282119915220830936971052242043837149805306177793520265061225794558904054833821194708200560628654439012237789334309712900975056652047235291138502475650048783773389739598669742660127924378090953108158485468432221717051647336216133690131276356627640112209341641994637324652174543153259281584486103901048792792297719668697314294921157308805864799634332737041174930872525605895954340632491611640551870310029182466820714395709405043895717223641102864208100666483538269523822171070426648318214769179411667740712976786352179352928249754314888792011958252469280344996126247589850827842029105042490216472823788996912103076886707530550529412389857298297110701978825694128018104947897133205537472976103113512103428267256872282923275025786448576565664750867319389061390595527449556339059019846418874662442719509815585845432255066274179300351720875236137286792964995485759844282703938784921707962047233085777792161140885517608852087627673326480087242127132728798146244490226123135247520059215795622153095569695996086475142086194959478620242938337903915246252230526546756701141717507467481450932835687811180877009624959452855658742436839765940305573900153613717509992037824732674831029023953175521120896118988048890597920780729148297919021929923518222770489640809440644138314085347507272420607697666133471702354809216875702653341637613772875161908736892632582463380530840129417626866442185995830030214881446525398986897759595046448032036780875899042000521878396789147647866323954793452803369747557432966411509553715756151581919868610987354294910322073263463805459985071190436340267631089189465266692177543709943791469825705489952156047108002828792626966314449943070359906337071622937824516603130779950132272525316970499396822309408592396460122887846189852766490060976695345654717574586308657071702516610618178414121256167873731078810189236642767826995873450275906540794308125480117740492796202131957808261645900510442725762431538174168605507434551410091096002268086322013222782892466900557243543192804)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428221703619034056722398988172087909147988979176365251014157,421299992195915426695535873532784269721205398613544470302778371599,3109852876785516261938224770578,51428123453277025217091041863591556649718505225279359899577877,37192960029470448070166,290170534095339424681733655,421299188432654153354147441752253437110523698179196638853600292376,51428123453277025217091039205135475934905746854524525680176665,51428123453277025217091033887899043579524212509569443810946586,51428123564025234878334187973274875615765271581304191387086363,51428123599943099117378458091697710785998753658103498376392220,51428123453277025217091039205622382524455656640008770141728285,51428221703607707419033084490556009351694437785774031773806110,51428221703620860933769062616819842515188884332950935166692895,421299187329245390578409749603685978540468167657023162448215977504,51428221703618668681313066262442536987939809908421451267878433,51428123453277025217091033887898974227076718677137578441748002,659898755609256899929359733239384720404248617086157035734917328421,666480773838541724097979609969614122424179560548691355188311764518,35421856179289668890151,5513730392619635083399982995045118155166879655328933238492629729619496,35418919665190212906537,3031295802897089882864768049342851311638526786577324537542785355321818396972625451,231611677620542276722306119930966692778475472457901027935516932220368773361196,51428221703602957360294906438081139258668512978233272931626541,51428123608922565177139525621465668951866023257652703941013038,421299188408134224700293220013201917809581486283307558945596288559,28272909931609837949872594659368069966239419207312010858062579462233304624,421299187329245390578409749609668396996958243488790608780425342513,3451291181573496496695872030949757279921541552602311277278025690820146,3451292827079255438079602474516990360029144809224797967146792837361203,1306838495002627783660961901197088123170357,28272909928323047145682064081450319947326066407678775158858256921901575937,3109777922941762106782305300227,2515795210104140825924909084424,28272909865788852138953381222427582081752036361933025739239037960705945353,671417287510505342224444517517286174305590662985362052316323032842,640152700921402427423500103048696514750537599089030472584875912971,28272909865788852138953381222427603870458803809759957851760030337337306893,1897362863067482330909131562796046355951616482086262218166010584197878296365641487,3451282942601178239618332668753383570879566762863176335530771323203344,231611677620542276722306098974127198564752199135785941052796351785082632974097,28272909865788852138953381222427516740890879595931017651960721293732622100,231611677620542276722306098974127243139017347981757016150963610500030698270485,2525685431496448285460685860633,25962752079892577412447866098560795,287758586387105632583102236,85080896363045947382709650666074058527,2515795210104140825917657984800,3109834742898240070094595469093,51428123513141593873021471973095295309549511207105314088202057,301057655846588688633409355,23042055367062242984571076682067788,24340129601038763005572956227252045,301049538270257990450392911,1499385808448518005788143410575708114506106986702977422620122916792271285310792264653732753232,2535608304363852120229200146257,603951600660335894496090781032434803640917410045091715591206514514,33059411797997385592659,28272909931609837949872594659368108081187584341867701328442753920877375317,51428123599943099117378458091535451509182526910630604483506022,127330170300720910052848345612898578918123622051982476851113046917923605137264679416934250,70000334299933334344716332325066783463557335110284696639890454386317509488253389804218538825438113645,3783299521305050683868794793838,297431321127621364546645872,24339961177118580614623372737949553,309521760167592153471823731,421299188261080506579712018941664292892925957579636153473183952756,421299188261080506579712018941664292892925955513600817217714171765,421299188261080506579712018941664292892934421388539029184494612342,421299188261080506579712018941664292892925958169931963831889604471,37487819466751489388408,309522645737445873887752058,33797732176031713472379,3451282952242904590874297196119137139285208694160543266768258562174845,308310325320554326405623678,301058836402119036642307967,2971207224918288568648252927873,421299188604416374762201251793863098254414523526137819903141261188,83086161735368459522452569527675793285,183030494195375733128435474923792494443553107582787347294120687092192858604094960830427014,127329866336246294567383906405787972268154235607862340537485406927200510708040878254894985,308311653486127635640921996,301058836456188620181385101,93547211562161028175344414271512174780365220523926,301057655846588686485729175,109625290238385477457649492281969434623558860058523,28272909926677542588360858039250732940818529258906560681522099954396344221,51428270755453713058501948595685764281211333886683383874891678,64474454409116214706438865913404895135,231611677620542276722306098974127867510872938810193585520486024355022795354076,3451289536069723825180105508790173453949523044937645308032563748450302,28272963879487195926315119964018766498136546466970169567213525351386755071]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 910972258798455622225548064144254470971238428754849862916564782560345355670854667458689404293864843390371915566046395261003309182781143284636327341373007689677147817177299076351698867379179314020251889406728874201592249889910176613977287943731146490098803932237840997384615599752869314403238483327385149557698916375120170310299539372713542381743797050621820651659631045975397751406663062599688789336725056190622546036168273937371697616452081106534745619397681990639403828019695178281474934409602892409694499044500916386345245108318333613671920065071151215367280834128378473074767834304952848269106778511048304630005811134553096881578456173136244881335091707774035599130749729758239904259058593929689433708087648610427309902586775909505332094157781798670740631273626651114623856747361578080710202479250975609859106139783209862225306752657614758018457099393995553214433831047397283778791587403537246731070210588679979358855172131998936637776658262757945915466371952087332409017599598984951803071914290414353392349855534376759098150879478352437191671614367049315729751038787299898883925363157912736019443809622817307803839615074994379100017564620006711914080722914576917791027856302594043506947941002282036847290385593571420788707431645125004131382329092324919549809101099639842248220806965056008412499128941191851792085882311634893527260888133124475108664710273486812301433887255002056783194338828013465175292846152244469207779896295428049988118249245451361256463719971032526268760700110738119208825962694534450875463606779004833015571403142723787000136433336909989372389714127553759766374862173079850301298891791498477860008197733315550969360744709437262412134449854350881066487112100207467969627494524009262359720308565070884792455120637083967178894864332048410994605664228170677909666346583911756855161980999986390914847644210975005499488821602117610541032743779568521260609242992653066890141624458846524743729024319987170949553534546466918649058436951747307542036001215428328669001712218622012318897264947929563928151474400269261827074937316165278144194072971216049105327344675581937648904116199049679265019881803340939626326995065418666387917875784790711718186651283487298724409973346907200372860249263113456082656074555200121614683060695974679945429913856684738855050401304713303334018224164325843593214280601055905249457576611821592760544887803678428215564264874156128489762370938570851196437862118489659555528637717714745767415029528093086333056028243596323447184117893972791734762204285316602172720158390563918643600781229876481242888960518553179361201736535974377689121217084335020031926026393870711770028740098523221464136820313515885786309379434602163299240238255978684225370574633490109426814418658834106709995470457139885534746579886744304516608544551775319449969069198265216003179337719266139028709807436463525081158041125080262076966261303865213011865929054159992829499670378495284525929184454915785128214710126880191206585077208969293495741810464670226551002178261515945589415695391391190382762841723179942473735870744736079111115763637880943998370333678937074723655602379900451700230586685817040805249372607388529607442926064324458896921147529610911786748890659984504832886486967840309330834740151787015755352272745328336210976166146911767510760562363421)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [7870416797987819178001300456386571,51428123453277025217091033887655585327558821849954691610226849,51428270743460265068738374569962324674700889284200118533140642,421299188408244972909954463167288023897519320147454228170449793195,6277865080988801888273727283288480253671233970667778912428,308312833212951669333340333,309521760131561157966475439,51428123564025234878334187973761693060334168803647722189926577,3783299521305122719464814522547,309521760131561158234910902,51428123567026429025843752312214879503530999203914056435937466,51428123453277025217091041863591556649730458823529916282089687,6277847121326288381175794381681667974982897410178825498841,2515795210103924558557679988954,309521760077504773130825950,3050435381382128947448821461215,7009650814386033525050572957488579081464992999058559154045073549254230682342985862705861071635916736238104808,421299992245125904820444933105520726060945635118402400631334547689,29856974723799011426673701659521258,1556422815785883616203659889851170703015590010285520154297368503497614345767587792000100774123,84416119937478124540857959035077734638,421299188261113437500336601881520432304189323652775093978843230447,3109849254287756101743765598449,51428221703612457299354409925040171327400765705587913554571512,573442738585053874951916194406947090335679391987193819993834892062551968639884015574555044643099384918300,6277865080988801888273727283288480253671233970667778912541,51428221703602957360294906437107454847093443839876694635458894,28272909865788852138953381222427854335561389463225055073088136254665273687,28272909865788852138953381222427516736238581610683812096797396582751711577,455856190501427350702143554602273257786389369747593132679689810266,3644650234838872560057064108380,51428123567027525731891125651199733947084211505036197540835678,51428123567031910236803118359954345001582360354095165338464607,10013482317144292540871760256631051748251039978360045763586000744261507641249929921640431924982113,3451282952443771846406670980599996685028126889314108760839191165579618,28272909946419378965763449038762830724204388022882662395896016150121591139,231611678281067552487534174525545198533778089214470821943997409593536866595173,515094354564990768219722445174337875965767860910402007760239735144,253228319048638126180440218127293559149,231611678348533247573923173076031224955619758331780987486591846849577170678129,308310325320554326405722482,51428123576011376341165676286459030896862639772157937894470004,28272909954657347928665725214683954567573437146053176221241819179059687798,51428123567027524795238047911959098575761816790596216826016119,231611677620542276722306098974127822985617757993273522969868396566518271226232,307104349664727064778846586,231612230528695720963786659704981238612807124196722793539277021076008719004027,304684727138066730312479101,6277847116211657071383193025416734060587540995505229050239,304675872178458608581357957,51428123608922565177139525621465668951879009873571388058415494,51428123599958080668832520601226406880918937049220392611131783,51428123576009914973332816574724566061244233125028450997809545,10705577341741408148701531698186812242443153802,3451282952243811840207842100042858361460480198079694255326707086963095,6277847108903167630160542213784958918659887295047847031194,85080734143383199721572292067683250587,297423793991242603572081052,421299188604416374762201251794528117900488173720899812946705559965,51428123567030448913571749045281126449035390252262401453765022,28272909901992362954226833589319591816431199542239886519775932779431113119,81091670744159159619976816494625862051,85080734004695224972547160525899837862,51428270743472322635663206472251896585764881616442905429193141,3451282952242904590874297196151806904965679681126973017991223222120905,3451282952242904599854494140579567220017434007136511011537666804986315,1742405240112682468663080184476694356144589,28272909920091306122189925367347954654966718596792939377889609466791244245,421300393930525267031442201292512378730547466055632075340123124219,28272950399513057876644044975052641345133882336730977292287815933674566140,127329866692000305057336648863653494755712748976094365940349391211802346109610914506256895]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 350671996673912004198198863342289440345884612853497803182333860354961126339000152116262081771756997352055945034206368358034420708897689805625053673730292656684474066215468355267404288969754957934700186878984882572950104533163816758238710100523680151643880667114979231549915082303707260034755691908117115323856285576038069739795850169166989711843061703628962581259658430627650692649101125864837128920361221285930953896666588605992115858587631553044701197382006025485423738891124795238550998500260400852087587902576865907188466340245748987560991353345332089538402338240513771766509887599859137429690777028930930228647206264953621442277845665124104610557710830799660568238794593276009155681302559678331314000798182218206487844634239822637431025191471393671235942054786504149257429609665262703385332986850621371046893199225954210218611085520009252765660268836529382553571089042349689510805269510764745141497818396091106475924810052815270870171005959368618011046618232951873293030873004581566933084654815733918836796440417725833100572219448839985638033689631000470053809659874380482841108757618448842682277490974389571424299650965823064991013075563183794850025635554504197475775222523405648519344122000744145251440883248766114860530073416335705948667065416299653553548682534304504131236064821114768427452781176940802886428908737363462739285281921905299091214251269133326099824545503157937818628881103539226043399294841211187895656241497246425168425264018032464899143653983129839759893017710147552214163312270002839394914747482268192915659831489882995924475351592989243241411193729878038871921189010965726966421143127904559664651850594673222446027222059023087332991265957635142169503767565160586969724616982908779239207725339451439680107674297851209007464540192662393125715599048681904557486686246773260161684386692894862833218859343531378866254389521466180894755204626064306404517806632661147583514534515953742489341841686230833255060981045652789937653647266412792964770839378661896997218966206996122579664105396164513742032114765545932411698051050961354343494192401116835249752202347534840787537264941683145825203922852066953260294418446161651968505552448474952272598234521248838039965155021732196558798117112950994731122405674757430598240978317130125491609938255659031114602411204679813449345164587781102780010459991033707832550908895450126885875943993029229105622986644319791433345644063310484371109316973934882020749384192012625445701685231977548332231176901782095963648640014007420640800746365349141759363243843438195477314356724676254642337977137132643646915012555383185131141800601941332656431216402011768728506330074586033668196508989156145533238012528402004520206700090688344814682274434880193123330963086659679416528977248621571687667929240041640121991908567520415189079731163898502293456441114753639946831709141587139947075818071124285693378078080292012144811975049716745971218856229304624954226005742890998330532919710047231990271510374644822773697251553523361635914325578176521329246609871357444624990871182490006867951500037901919723583075966468276748093834688962618259579394444961528641992451237379289025611601046258418583583033131101523166144)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277847101230105617320683658979915979505076184489917329982,421299188653489168836362410674838886280860817861994752161270903362,51428270755453713058501948595685704844372969811582240416510531,11151712112846476792593413095096084874974016192,301058541308287835116974785,421299188310168251449890829922196045248016601623229135437909898010,421299188604293653931126999336893858784593187107278199454419563293,6277847118768303682144136830391528117959244487022651290418,23042055352555133149195526585758517,28272909928320435871360143222252564258926336566721150831652530719279723323,28272909954651923531843490251067597849290656394805770822650150984252044157,28272977359458118089239580651792186402672052561947926649050503159764235263]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 32791837068557187820823392249179069109750612021655763690265692870151973659962808714347427968841099594668565676890997759604687736097324452932278141363580680033018289171411948949752781856612004434341910662851458238486232607015365282964455826177296272239300124854308966101231619309733806227520016467502827640994753426197049026294918786493960986961438616422618779746709710075188129691638569335821035759261713877935038923184583178443266362809884899951915839431004348313956607991485129032625389005002679623225646347452976370429313153910579844031225279905691995612629459861094074850656424633385500370963109075575848321199461983461519556730453984758702301872689689392753880316328123033549913837604257456382259319331369921438993022644261487444353277915170310748447761455465326317483456360751185943263633986222624751298662836547241860597074455463952552983378703363975134385248643903295152259465593064631715856037974699949485512280318219240148386664483742347681319329652233708498637892054715682967182767691451114329704610701369978842182276149795885650845695693179589334763792724021771600020902935050474697037104225842064443326160759915028361896848716172955939898058616924721916683273547989255846004337178212521759149551030839475594307046081441059615074300857095360250721859484827602381407394362990779201461606880288759913983145553286303106563318866962481356397355368871509678451058502857041803007515237058614453507350697614553632653902232003049692786016557277551302334667066099977198128747628150236230643689430218185779534070116557867936999855106044685885905136435917612756422713156253565009770849733092982242120575636579196594107987038661300270029749721359460131783570827611087845460300462686391057963702787019757942125925018036176552579533519009205733372600609936483158614831022901295783735759291864964452112546386532056395556675835513682304568152846765325774321602304215666244604198960186908218501100320054890894987711306004743198741766579659715424340756646402883949136855562778796648211132692695693685006738118785491218043600940568205838426288557983014023042765720737727262716552592955717380633584855413515525214628362507894289527389949609011007831868400357552537470153343657778204978810810607101357253840703843771103635807309242665248355293438234659788071081418358956062426916120161382683271507151012458464284033780039603154563403371669619794797013039850118120637238541708695363272513423148337930306801798536005144358189464948857165621736760471952774864654541300859729615840792877619409690756723625230966579418946835483313041114856590129455750015192534698607281321523877332447843137919918042337410209863303506045800721576612362222609508135557855052524827019614458076189481071046489115427583383150278342484234109663618822750138316365693399160351316514728373881867864104572885746438034361680497338630157605101104223248613)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3451291181573496496695872030949751295961344526484869206972794210628608,85080734083962072817891212690069271554,51428123453277025217091037875907480159668216591497006181954563,3451291181574771619789570170392914650194158798032744042598161888228358,51428246223531611214516640171633573663624452997257990723515411,51428246223531611214516640170659889220608310429722291299333140,296221952586148968490284053,6277847119135150962439366535533217511822105298770225706025,25680714168521618994219,51428123453277025217091033887168767856383669033175014024426540,51428221709610095178790766941307961783352664570189104452383789,1383075040069301583723631942694558108365877,1043086265026529645096008961276214867904451050835424302226603889510965054695896787303980250190,3451282952444384856596369633819350980001224404625779020720714749490255,151550166658241963561844463319507186781,144231623374467984417060328283101475934,51428123453277025217091033887168767785056160196108184011420767,10385851615280202795499763614626925,189993019505112746118610826397847986207957764927431659459397616425116329763007772471768174,1236237474771980884148270402580591660220813736856466551,10714353063305841161657626753967936039873010589445013213186166756756536771716239826640327123317886,23319278725499609592959,766338757474378127114341286772362402201034748750378116,28272977359457315404929999156296409153603141540512984263666138588208084106,25477222261018951406507235310744716,3451282942601178239618698668687055612936638375875766039414128610555021,28272909928326261021776569103547938349933544336389340432306513043784643727,28272909878953692164639845659619503352646050837553975015077104292495013010,51428123614927875583349058330355318046829813689064491938919572,3451292827078985697912322605302095721334282172654127449229576949904535,231612340956645489099873740540531556967107262955856634492075862343295056131228,421299187329245390578454427329962843296822689473065315467483067570,28272909933256949543323761348717471806598388081669358428553270309325550771,231611677620542276722330660811708198192886059855559858213369757954892240958696,421299188506213939315710106948136289915407155298826801497324303594,2287990063768978781201242535147,51428123453277025217091033887331066781144062477945005967062254,421300393930426491443104759023307517697003569392170572186389493094,421299187329245390578409749605016099001880054054000874947169138116,421299187329245390578409787723952110492020551923404701905883936249,421299187329245390578409749609668559355342812279641055427283564028,28272909946419378965763449038762792609256141689345778722801437046001808895]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1857969174713945635286990032140587059963326020221002318504258704285453556259455788604673715828770251161248083063590842063884566707573366070496887001314611536423531386294979207840664676244158577696391742956931177556826693997371826127045181086802751672312970805287355616263608372828194029107477814039787997867072192870740911364765836887997990742359991503751249506277788411380716088707066777320426446219286207113666860562939437152182913753727604362862133911201572873482483679275697779372711335674401355840779652413091512588473757896146140736561296036532809360628972206288503342531739996576319559474789044139389343132689125449777053080365691617919471278247576832367900040702867698134613260543621038214255360496790207428996569311614964397260096675556704525517730911394975088665429964953244451721029448401364576765073625492706528274031924691205878408234719549700782964519925256181628808397323631980690897798105802273372701828643595943408779284008699700275262587326850158501434848122348829152030832415992260101294569795290799309800269709821894130995120255809382627283539516310011261610232018365844580733183881345475337147241604517852109462222414321136142890233240982837425982516492888515050951343196031978291248376216927127708813003307527518339004021710111885120572839143664669097150897662528502816488378031824624385966789026395601542691882581048151296161738150888849477366289329116759332630699441588841701286795902824076682476662073484319195931724501295147488615594548593528387535354157599948855015237486557618017782957667803085040343220503871474266034516652796331766205896696184565430108191747400088143446580188921008482033377738287185000903366851483685352985592565509272897963090980816022845659476460693918028154315773131646053965384469164529908443048331942500946690952018304821738413966384193977951471614361211504986212243707908603143190353785033894247281927346696999324677990492600363706684841331662329524910673927097493949130356345837068595489023831952835847847094186121625362042342726354770017725063996650540198249015632124219625049709732032278999011819691313335667280977378818598482945883927140308416151557154918991315596481603923475032928319432984376520893695676448525211730431175937450271330621963418674400865664009381755762513301976898794359504288482789350211866226763462632276548498735548265345670224900329646371542983603375012068021685138101168494623498740492938131657084753284805900655594850014350911009132129733401640373498367280429630814218639257851281404129640104101990985339865503650665493288261183745027204864788399739641016229382093911862499550143868795605614389789719634538105425492858196581375492634210803033424490383062511165980491013347149328756351529042045449484730446540265380785091812252447303890309097813403683757379556173233676144029595871419922610931384209919208950065723434857313400829605117732739707959022030744089076379214889978145717467279953375067313073582932170227758289039709221273273101763972939276275591126799223775628446928324)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51428123453277025217091033887331066748503065348350018249995880,37192905966452840248937,3451291181574649071029941904596961983017254883260141490090839037097578,6277847116210675816815056723535079660705749202624769341036,421300393930567185456117919898080689760564363128689629152628618861,51428221703602957360294906437107454798736411055291531673908846,6277847113287672542153250887127709995273183163312904255087,51428123453277025217091039205135475934912682938387033064650352,3451291181574649080009407964358029512460694495468984362856888581142131,6277859094678095380895374320935968603361378302647891572341,1263255766827695813455123735332400299161206,421300393930543238386414843721040192833659098652341811783928821367,4129911850349087022102288152185,151550166658249220363875655156866922106,51428123567018390231587877149755933017865549283198368358512252,213351479175073726508293563716667061887,421299188310165265967599589072213099121772589896547246366501287564,9367358125867207164518142637072200617679968248669205575313,36750094003724708787858,231611678321573301308899411095059098360857211280729561607934513421561795360405,127329866336246294567383906405787334672178791909999009325949319793568678887650098554222236,33832327020620519869034866661996189,51428197183674303506073172703555040254022837784593655051237022,2079954714274128687559286910703878406125217,8544962683097330852626505410774753843779334149386637848348053834448855348629683796051094204757677,28272909954648508788505426938278605658265685406183845874264669272050415357,212686865038479994162790933477553125181,6277862087833448634584550802082506008375037894253209368441,3451282949229895757888690429477953563847612835047658469755499225986940,421299187329245390578409776834916206326922939204831191505027643261,5709671416645863184626482239645457862947256195,691536855501376456005062761150193976915858,336095398351193232072325018,51428123453277025217091033887168371644243588874470797853243352,51428123453277025217091033887168540004088931686188184134137830,766338757474378127114341167914394331008193157284149223,421300393930525267031352987420687536830479523844294440781328857074,421299188653444267486934102677208644022666483677852617859736188916,1742361374290747351805715025663670698817526,231611678348521721609320441785083001334842869606841674525005375114787366549499,15543196606815782091533866314670048688826039291931298129373576103900014246399442860031]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 1103703912546218537008020655057295515915461570493018776671093879823430728759795989848966255079488303191528354702366364426024386946139606247955892642107961666983977945824695477950565751426821525615093949354875786066028886970703030530552128513330814132885761376930747037735648062815944439294603792951429459011252885722115116333943154684366004536468123146704327232509946114936186262074324654580728157431452191646494463648214065369256375387150396711702208961294076696001491595165282469696903445167317084695442346332628452543270484038998428300123681756496504336379335885336725043720988158699499820016142270651486973245030884183461624282417476183703888273860926671965672077644815079052680919169378821473179482153759261137355879092172231083316110179478890660392304322790458696565697025964375253534880363660669022754605642727712131505217357094716234709019365062401293849869725583105489688594924226827888135606718214643529189448325806520160876382591694162155809636783257741979680781196977084296396145527994218646765811034602553930866185931962612867094454382702769392168482944051026602129602554969716334360332298821598809986669099561706958228534664596038630594080394800270871233059883414163955390581261455446666594123810775882502176133801617312817379954620155751399084251206457762596909771096916790359157364091029495692783202179291472403595600154134761286989889686230000979348859947580025783309827758245090333524095167702432173469614023586418418048786937579978095673900509380455555779849800388617761692303730104820321259057850802169238508198065573658120266470253977965671806418871826215752275648557766558021005462120226881210096775444521981330331114241337599976987192203570917745475801982333108875903130067882522312184868840568906718988511015682650002248868535636712203616290670919851397578281326671319076767202073951528946675097865021206677218779484046990695611990088220475502912465349578988071917830967252392274840572402335250012626539171525609677042973283418580230432008029974277694739936782156141211483525099547775806632403936534122601400538412815660747694581613580203610482180935174595613577700824133978955000696735767152180616250667839185906003328575972065929659722078527479872575523966023040184864699112133679156663421926056272120094181491466009826623334933762808703432014180895588516966102836520675392829685763456268313280071536873580617144041280559450263066690680741854969892743236611830781968597470133080431022789680990365584153137760119648416437734166260352435000693437036188259961785389865429341799361302219486120604614679305620380412899714974686181969939984672380289170876423221031591733258715848837692575428361958634169315821909681015796499115508495767338346646635177679485580949964920527708379800200329972690909637044368898245932346994680019592279718837808030603043183903810245202761052517733251332175284793519604853126922614598238439617165147594190081633678083593997457202591952293443755822428980679442223507867172904)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6277847101230105617320682847554676046329952079323375515880,8544979008233592497327313372661659534882218435764124761961212324599125397399386579565729568176390,51428123564025234878334187973761693060347155419566406307330447,6277859094678095380895374320935968596425294440142923020743,127330170322957513872755716376883957586915406962408204834044982785421821710943738527660508,1897365583239020421965402337888035288683130735547517058265422369256006679977179647]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 53013189428403532943793503702356701708707152333470630367610172889413660538347047711739235477788647385892517461762141282172964314970379845898669075881908468341157940636850908687273842430084683827122260897470054423906246191558004766075931831783576472771290931400260873050555712985514509489863388617459047669382710926491253717679162412006389078572296600513281857322117445212092127116732257156963891938829108383572619072456677985648897549125893118907290281135900845060034562979300627214798108975262536044558421187419238804204656667670661211582218518107573153856925364262411353067627075163793587014587367376203528526355799235328040379632630020488981605703394345410753403143176004753534603406890473561083325029638021343269314273621659223061420088319384109527653300837640866722855842094245728187512702527125617850027716694962749877454512582939445303014602457268042028801726313776133710153340987757959419726393449749441290403335715378428262630342881474948013736640845948662987815598909146616497062893203965635771239876359691776817834716325423549591417217586364935224166455881591856569014151358792251794920075967708022919591536083296095520298354691685944618306161055982795303105578296599553033278685280722171555015757025895846623845978483220200359256571758685365608119147870530844437164669771341900364044820355470641375994359517176655059060916872140514405578448720477376950883510772029646926341207425867397286743284542951402157653295328662094180279551898560774624555440847955265039909429596643593913797825485119120150286952256139563743674747190838193266232216665402185836935212581681519360404171460940051673891779695448747164965103199841609789999106995091737653948451080727454567023370079835957757471345219424625596984699615115802252957016566448514853935351598477520597520304047253077162716336726753518014167315370763748420350671787147838937660683976464655262130757298279147807390777262509110045599209976307462987845926509416573727694084123690623705515421127220933836452589121060543904207635946815516994947550300028435050764021707262224553845774514057725118573870550561448710886271034437321280409835556447793457757630237418827197548413230833611306123337393000629829824841704351963866269522849199756559356278108273318841834485413171504967855266236880782113531665563318044192102733008717821479336652968910637583804602072334303926449680125853816857231296885472113019668933617562159925561365772059842163057481407922448495437190394375965575354183041415979175888044156820873586766865043892499972080066301259244811158801438513166314712955089181408368872071775769815820496140699430048952601236637466164546019311144884753841353912957929644033277632536079416986041580871693712202287423084316336295243784344990378993550145869993059831067037526446600695566315234662094357755149632307587211826556452181354973617085992)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766338757474378127114341167914389165811761728432552608,6277859094679567251857878296526736789045168359481482853027,6277856101522742127206197839789431202184641478374160513701,766338757474378127114341167914389165883823721590733686,51428123564032907940347027832559748353513166267402526928059257,15543196603199487915621893134456473979584286695312879293357650568389167141453181139838,421299187329245390578409809502023431143083943090790527705988119448,3828733725922720096233294552106391240011867528530991227642489672088475,766338757474378127114341167914398610652818257900125096,6277847112922297132820525157576788787241686360988597533654,6277847101230105617320682847554734075654773334655200312308,28272909951363325633496950150269256482224068777700080750210020049851169783,4314012765932240782156230310704090352431745265648586560605717307243519]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1498954839045332824780048375421337627557514039290146828550568316526625969950783824794124503817754364326402241057033183083547231664185963328299080222476517355155000505316086606392605239855923493099531636015063980765735144987243219798148920878092730193093315209998794230461087793292293512442984463681895308848199263558052245459536863023694235565937695989149142005634774334218435494111973727144708943937611244979697756688341098519305991839311676257878256236897758308828843121916830934801883047834912486964632617327361472780714290148378752993314061847571109148903961934391736591156461956637377071090212083636196850847608643655843683070995703575610424169931488784717695361232550588397649913569900114550696044585868842857346550695167613920432726399203649227842656335146324312560555949674846028679200241444672720826529855506203319759210375750676379083025145922597754891524168902380482751054683559826567200210014057969164830207208573442138348548526263110310725724176070145305169578435224011810165945680624487110346915051820352961679586263642906688769862149458057391992117367818915900949190342541473480766811944131013803048373274034071077983888778136598809294490767059755171897459095943747633621975737337255403093328593625794857299808656434222011809827668259347026692462051350643306720318706556765231403815289128978559876248371516397912058597823594164830227139879604571770655250576903938110058111070125607887979203968953473724646895521592857772690148564318078189902107621259916379334905780810278178785235816763720195559777557765037009849229551670915199378872214985570205207930819139578009496695687274514756196466630319569196641099084207677827532906623800683204863389109591175727610449838460312707437967764228408413654296521708238489364693182510804676330857555756239314645552828534041859340806895622613056355500145204805431416847745579546958123026495309202851007219038883325730775899102015611063900410868960234089299290883016976634603208348191757935249177652116380902703751326084202434146919028334573138624895894946147466475119283604230624547761328785787323914288429109365391459911641824714614748792686515122738554710290879854212607382029043895245991164289490248523727783274986161354536176106245894665524546564473218882821548425315394004135321383229388709034860271379071844510821056141434521028740667913986658730538483969228749658082869153787149996892827363486267748195433138352478980544987494097376883717272059051307274511036693792299014814424012330293320732821351321572885136204617208554191772458283356097112388170123272719571514265134945332203123810712529508966992684378415932660812611495408048683857664678841593866972446034807762545352108558245286128124355115817630587171808959568048895707366517846041468480501357423335761835730294378830596328768890944629639100036493409511465852677615433056428021909884579011195273367929691930335765664397451418065743503788437317664043492257)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93547211605759048720012349598924458717256069594151]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 40 s22 15360 (Replay.Compact.unpack 40 15360 2528005922183464254794572134943591008544350303661096722773051008175396573116450626780303720429082026758937908116358053887935773336021411355715516259253127736957390545437424785236108110642555320471855341264781242201)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207097394350239156608506459221628213427164436076169500033024 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15399
  rw [show get s23 15399 = 116696714934482728207097394350239156608506459221628213427164436076169500033024 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728207097394350239156608506459221628213427164436076169500033024 : Nat).testBit i → i=29 ∨ i=57 ∨ i=59 ∨ i=65 ∨ i=156 ∨ i=169 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207097394350239156608506459221628213427164436076169500033024 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207097394350239156608506459221628213427164436076169500033024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207097394350239156608506459221628213427164436076169500033024 : Nat).testBit i.val → i.val=29 ∨ i.val=57 ∨ i.val=59 ∨ i.val=65 ∨ i.val=156 ∨ i.val=169 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
