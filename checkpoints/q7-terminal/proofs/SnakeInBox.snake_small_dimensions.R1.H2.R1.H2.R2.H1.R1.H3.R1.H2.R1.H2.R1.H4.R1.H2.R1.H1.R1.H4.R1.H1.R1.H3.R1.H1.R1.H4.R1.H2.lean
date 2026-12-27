import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 1275158531)))) (.fork (.fork (.fork (leaf 2348900355) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (.fork (leaf 1089541) (leaf 20341569134595)) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 79791760605864921497911300)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))) (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 42334217805837) (leaf 81000834017446539126980612))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 112711552868493) (leaf 7526974222789667537028)))) (.fork (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214))) (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (.fork (leaf 97316511015049) (leaf 114908697059465)))))) (.fork (.fork (.fork (.fork (leaf 114909770817679) (leaf 6493974569610265067656)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))) (.fork (.fork (leaf 7674638256168252850312) (leaf 1204243)) (.fork (leaf 14844816416771) (leaf 83023128322179)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 29138736029715)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29139004465171) (leaf 46732801122323)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861)))) (.fork (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))) (.fork (.fork (leaf 117108257235077) (leaf 117110136283269)) (.fork (leaf 7822230220957885309074) (.fork (leaf 7822230220957683957892) (leaf 7822230220957885309060)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47832447049751) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118208171532435) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715094462613))) (.fork (.fork (leaf 101715631349911) (leaf 101715094462601)) (.fork (leaf 119309428007063) (leaf 101715094446217)))) (.fork (.fork (.fork (leaf 101715631349897) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (.fork (leaf 32437673631771) (leaf 50031738724379)) (.fork (leaf 32437673615379) (leaf 50031738740763))) (.fork (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (.fork (leaf 120409073868947) (leaf 8043492070650799079562)) (.fork (leaf 8043618171440365453450) (leaf 85835946946058649289785356))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86440483642843358226989070)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606352326811) (leaf 122606218076311))) (.fork (.fork (leaf 122606218076303) (leaf 122606218043535)) (.fork (leaf 122608365592727) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (leaf 35736342749213))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 53328528777241)))))) (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 8265006124671624773784)))) (.fork (.fork (.fork (leaf 8265006124671624773776) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078338083)) (.fork (leaf 55528894275619) (leaf 29140078338053))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))) (.fork (.fork (leaf 125906229436579) (leaf 99517413531813)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))))) (.fork (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412526040113556504708)))) (.fork (.fork (.fork (leaf 8412526040113757855876) (leaf 1368103)) (.fork (leaf 96218610196643) (leaf 100616656707747))) (.fork (.fork (leaf 127004935774371) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 101716705222823) (leaf 97318121824393)))) (.fork (.fork (.fork (leaf 101716168335497) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))) (.fork (.fork (.fork (.fork (leaf 1400875) (leaf 32438747504683)) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234)))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 6862972516324592599178)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 24741897609229) (leaf 59926672416805)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (leaf 130304007577771))) (.fork (.fork (leaf 103915460059301) (leaf 103915460059277)) (.fork (leaf 130304812884139) (leaf 130304812916909))))) (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 34637904994343)))) (.fork (.fork (.fork (leaf 61027123601455) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 97318524510375)) (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622097) (leaf 35737416605713)))) (.fork (.fork (.fork (leaf 91882494582086001678942224) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 97318390276241) (leaf 132503030833321)))))) (.fork (.fork (.fork (.fork (leaf 132503030800529) (leaf 1466419)) (.fork (leaf 63225610018867) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103916265447589)) (.fork (leaf 103916265447573) (leaf 9002857885867424759972)))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 1499191) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 101717107957911) (leaf 101717107859607)) (.fork (leaf 105015642841255) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))))) (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 66524279136309)) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (.fork (leaf 66524279119897) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 136901614182553) (leaf 9150449853405299277976)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 94902964506261946789871642)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (leaf 103916399583387)))) (.fork (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))) (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (.fork (leaf 35738222026805) (leaf 35738222026797)))))) (.fork (.fork (.fork (.fork (leaf 35738222026781) (leaf 68723839311931)) (.fork (leaf 33539064504365) (leaf 33539064504349))) (.fork (.fork (leaf 68723570860085) (leaf 33539064438813)) (.fork (leaf 68723570860077) (leaf 68723570860061)))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 33538661785629) (.fork (leaf 68723570810925) (leaf 68723570810909)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021037) (leaf 9298023808194401697948))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244527)))) (.fork (.fork (.fork (leaf 35738356244511) (leaf 35738356211743)) (.fork (leaf 35738356146207) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527)))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)) (.fork (leaf 1613893) (leaf 97926090784102505085681668))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 8412670172895966150788) (leaf 70)))) (.fork (.fork (.fork (leaf 198) (leaf 5839069255)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729796874311) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (.fork (leaf 6107537483) (leaf 7181295691)) (.fork (leaf 6107521035) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))))) (.fork (.fork (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 59928820162635) (leaf 51132458688581))) (.fork (.fork (leaf 59929625469003) (leaf 59928551710733)) (.fork (leaf 114912724082885) (leaf 121510062301387)))) (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1695823) (leaf 44535523139655)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 114912858300615))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209)))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 8265082710607389065360) (leaf 1728595)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))) (.fork (.fork (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 121510599237843)))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510599237829)) (.fork (leaf 119311307415701) (leaf 9003002018649834406084))) (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232775721031) (leaf 52232641372183)) (.fork (leaf 119311441748167) (leaf 122610110881991))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377))))) (.fork (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136903762043033)))) (.fork (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (.fork (leaf 9150593986187843240136) (leaf 9150593986187843240088)) (.fork (leaf 9150593986187843141784) (.fork (leaf 9150593986187708924056) (leaf 51133398212635)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))) (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725987057755)))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 139103053766869)) (.fork (leaf 139103053717709) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 105785658228184424664186958)))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202699612375)) (.fork (leaf 140202699612319) (leaf 140202699579551))) (.fork (.fork (leaf 8265145767599913156766) (leaf 53332690051161)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 133606166798563) (leaf 133606435234019))) (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 133606166782115) (leaf 133606435217571)))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430971941) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)) (.fork (leaf 128108474425509) (.fork (leaf 125909316706469) (leaf 134705812644005)))))) (.fork (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 57731273252903) (leaf 108203214782563847118798886)))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 131407277777095)) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 132506789404841)) (.fork (leaf 136904835915945) (leaf 136905372803301)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (.fork (leaf 128108474212521) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150634525732254580904)))))) (.fork (.fork (.fork (.fork (leaf 67627280851019) (leaf 59930564976683)) (.fork (leaf 131407546245323) (leaf 130307900334283))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 68726792233005) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 139104127639725) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (.fork (leaf 139104127590573) (leaf 139104127393965)) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140))) (.fork (.fork (leaf 1957999) (leaf 132507192090855)) (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 8855513644349823500462)) (.fork (leaf 141303419363565) (leaf 141303419363561)))) (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347153) (leaf 141303419347121))) (.fork (.fork (leaf 141303419314385) (leaf 8892402629997261095088)) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255348851) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435)))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))))) (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 16309182643)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 134706483732693) (leaf 134706483732661)))) (.fork (.fork (.fork (leaf 134706483601589) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 140204444672243) (.fork (leaf 136905775538359) (leaf 140204310421735)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 141303956185305) (leaf 9187586568371679461560))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (.fork (leaf 67627683504187) (leaf 67627683373115)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 141304224719085) (leaf 141304224653533)))))) (.fork (.fork (.fork (.fork (leaf 141304224522429) (leaf 9335178535360133824700)) (.fork (leaf 141304358887647) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889394241)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 141304359002361)) (.fork (leaf 141304359002353) (leaf 141304358969585))) (.fork (.fork (leaf 141304224751857) (leaf 9482761497348356702400)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3383707) (leaf 3178761)) (.fork (leaf 3211529) (leaf 3326217))))) (.fork (.fork (.fork (.fork (leaf 3178765) (leaf 3326221)) (.fork (leaf 3211543) (leaf 3227927))) (.fork (.fork (leaf 3277079) (leaf 3326231)) (.fork (leaf 3408153) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (.fork (leaf 3522845) (leaf 3359007)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3178789) (leaf 3309867))) (.fork (.fork (leaf 3326251) (leaf 3375405)) (.fork (leaf 3391789) (leaf 3440941)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3506479) (leaf 3211569))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3522875))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961)))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (leaf 3178821))) (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3293511)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3244369) (leaf 3391829)))) (.fork (.fork (.fork (leaf 3424597) (leaf 3490133)) (.fork (leaf 3539285) (leaf 3178841))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3318163) (.fork (leaf 3408225) (leaf 3440993)))))) (.fork (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3457383) (leaf 3178857)))) (.fork (.fork (.fork (leaf 3309929) (leaf 3309933)) (.fork (leaf 3482023) (leaf 3252619))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))) (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (.fork (leaf 1105931) (leaf 9664782352)))))) (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (leaf 11543830572)))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 14227767303) (leaf 15033171975)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033491552) (leaf 15301640199)) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543)))) (.fork (.fork (.fork (leaf 16912539772) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880)))))) (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 647179) (leaf 1695755)))) (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 102264245534736)) (.fork (leaf 9664323600) (leaf 13892714512)))) (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 86871619387416) (.fork (leaf 92369177608216) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 138548666662936)) (.fork (leaf 92369580261406) (leaf 94568603549726))) (.fork (.fork (leaf 95668115193886) (leaf 102265185058846)) (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806))) (.fork (.fork (leaf 138549069316126) (leaf 94569274638376)) (.fork (leaf 95668786282536) (leaf 102265856147496)))) (.fork (.fork (.fork (leaf 11274936360) (leaf 13892911144)) (.fork (leaf 116559507521576) (leaf 123156577386536))) (.fork (.fork (leaf 125355600674856) (leaf 131952670539816)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 95669054717996)))))) (.fork (.fork (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 13892943916) (leaf 116559775957036))) (.fork (.fork (leaf 123156845821996) (leaf 125355869110316)) (.fork (leaf 131952938975276) (leaf 136350985551916)))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 12482895930)) (.fork (leaf 13893058618) (leaf 116560715481146))) (.fork (.fork (leaf 123157785346106) (leaf 125356808634426)) (.fork (leaf 131953878499386) (leaf 136351925076026)))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 14227767375)) (.fork (leaf 15033172047) (leaf 15034081376))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 125359358771296)))) (.fork (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 131956697071716))) (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 136355548954736) (.fork (leaf 138554572243056) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [1, 8] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩,⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [4, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 7 1 [6, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩,⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [23, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 0 [23, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 24, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩,⟨(m.upC 26 1 [24, 30, 18] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [28, 31, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩,⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 42] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 44] (by decide)),(m.upC 36 0 [38, 52] (by decide))⟩,⟨(m.upC 36 0 [44, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 46] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [43, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [51, 53, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 60, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.upC 61 1 [63, 57, 53] (by decide)),(m.upC 61 1 [63, 53, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [63, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩,⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 23 1 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩,⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 50 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 51 4 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 0 38 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩,⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩,⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩,⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100441602,5100507139,9395474436,5100638213,9395605510,36243148807,37316890632,39464374281,43759341578,39464439819,43759407116,39464570893,43759538190,43759800335,81366276542481,81367350284306,151736094461971,81369497767956,310099059052565,327691245096982,362875617185815,433244361363480,327692318838809,362876690927642,433245435105307,362878838411292,433247582588957,433251877556254,59379265671201,332092513292322,340888606314531,464033908625444,340889143185445,464034445496358,393666775060519,464035519238184,94567933251625,367281180872746,376077273894955,376077810765868,499223113076781,499224186818606,23356280879,19596021808,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,230917039886398,160547220000831,230919187501120,230921334984769,230917037920322,459649822396483,477242008440900,512426380529733,442056560644166,477244156055623,459649820430408,512430675628105,477242006474826,512426378563659,24430153804,28725186637,24427991118,398961164933269543421546576,58794086481,63089053778,55033827411,63089512532,63086891093,34536232497912903700567,239715280654424,204529834561625,239718501879898,239714204815451,459650896138332,486040249208925,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,521223545458787,21745864805,25503961191,29798928489,21206896747,56109797485,59867893871,64162861169,55570829427,32174977212080062009460,208931102888053,208930563919990,477245766996087,490440443531384,543217001664633,477245765030010,490439906529403,472846644777084,490439904563325,543216462696574,204533591281791,490441517404288,486042931925121,490440980271234,490440978436227,481642737930372,34536448719079703908485,230925091967110,512434434576519,525629111111816,512434432610441,525628574109834,543222907768971,525628572143756,270509123408013,239722258862222,525630184984719,521231601340560,521231599505553,525629647851666,525629646016659,516831405510804,31947657365,33021399190,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26576785567,22281818272,66311590049,67385331874,65774129315,65773605028,65772556453,67385397414,66311000231,66310475944,66309427369,67384742058,67383169195,60941766828,60940718253,56645750958,302267762492004626020765871,274910391472304,266113224183985,266113223659698,266113222611123,274909317206196,274909316681909,274909315633334,257312834621623,257308539654328,547622564827321,547622564303034,556418657849531,556418657325244,538822176313533,538822175264958,538817880297663,266113761120448,266113760596161,266113759547586,560817778692291,547623100190916,560817241297093,560817240772806,560817239724231,543220758712520,543216463745225,274910928015562,274910927491275,274910926442700,270508584964301,270504289997006,560818852565199,556420268658896,556420268134609,556420267086034,560818315170003,560818314645716,560818313597141,552017925607638,552013630640343,379611858025047785011482841,25962752060549764298613802255945947,25962752060549764190503218990452957,3723878398533908715133967536351,35421892403824187412706,295012731564574974149791972,2525699939344351588941450088678,27451673835331179581675,295005647204103767823323374,3367337155829698736959615799535,1851340786573205404646491160354512563736816,33588581533914097254983533853282547,311907879299243541086212341,23909610725211147210998,2416152824,4026765562,6174249211,10469216508,36780085502,38390698240,40538181890,44833149188,3490025734,4026896648,7248122122,11543089420,37853958414,38390829328,41612054802,45907022100,120960507810069,129756600832278,116561923903767,116561923379480,402469848453401,411265941475610,398071264547099,398071264022812,411266478346525,402469311058206,402469310533919,411265404080416,411265403556129,391704363136410020340699426,391706724319651455163306275,31289353326164871090468,33650536567599693697317,33650680691583862575398,394124871286943072905269543,33945864629959086248232,472847183614249,481643276636458,468448598135083,481643813507372,472846644646189,481642737668398,508035851194671,516831944216880,503637265715505,516832481087794,508035312226611,516831405248820,25962752060549764190503219527389494,2525699939344351588937154498871,25962752060549764262585005237047609,2357267556681259372349974155578,101210296636,2525699946428766109927489311038,110874169663,37635807919851809476932,379619974628471217820340550,93181881081063554290827707446968378520659747344713,111947714890,86177911116,111947911501,114094936401,473913975381508598435877202,2476177510334555939557612818771,494455678061052546466845013,2297839181240535331792960917847,23041778044314926414897535674814809,2416735834053376898483818205530,295012731600610359648588131,4100197654363700845708936089956,2060145022143449308805405741413,117296390357397353511685126152612004619517305622886,2139382855178826834701491671399,113021456744,82956423529,116241895786,116243075435,301056917940763964056211821,24989077512599129068293972283920750,2416744296976998214624686018928,85080409585215455019622469322819801463,291385511383846930658562425,295010370147117758516138363,85080409585223917500413821525277938044,2387033736919700929549111398781,278084965896596592349352319,291386101679666085457367425,3060342529211794655077981491586,2416750342639168027681126224260,102286266757,113023684998,102284235143,110874038664,297423793991242605182685578,308311653576219430940381580,28042366043830084112782,229723062631056051436032399,102284431762,3773395991840173693419877044627,696979375635865440794415236090395668844949,478750269027835068952154518,484784271504135513069195672,3819501137640591770,3773396000105323967912179667355,301050571450086497807700383,308304126367774272855937440,2525627403204806843238224007585,162185370026511246986551563982979010978,113022505379,2991065041759606170366186557860,308303240906006947791933861,105505984934,470277161668759962972721575,67797605706495997883648211980384342443,664302963572076130396118206641637491347887,102283776433,1881890119114936044387171766706,27009186215327559356851,3763492480381354750471275680180,111948763575,301056475002715806500065722,3050424501049752422387882791355,37192671763905632932285,111950074302,4129922732009881355041239863743,102284038592,3773381483992414502928971338177,1743223907391919235605163545027,4060590826956706340654743359940,37634727005355653272005,284125610047548079492993479,2525681805752007109701165846984,295012731672674566863458761,10385831768338971542009828030419403,2357267556681259363553881133516,101211345357,46773449806549502104435078530350984275945695023570,2218609807291405805607284117972,2218609806404935159401411449301,2377066125382031045289468236249,2466266734841771506305476989405,302259054529800367040696798,34536232493505190302176,297430878405763610013012449,3050428136091370625695795515874,2466237713242430244858865783267,2357267557714277038278685790694,3169281252668854067275066937831,2436495720376259463441191571944,2466273982050450724810612576745,36749283289814641971692,302259202175839138057359854,308303240906033336071000559,37634654943360616010225,295011697718145550341771762,696981374102783336584288512231770889916916,2495908376090808459675139052023,696981371668389068341547113952125842887161,3763492480381408740881655828986,302266581756288516842918395,304684728327017044555895293,3050406367162458202950262493695]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 49922900404035756128707510231624691602820819253290421983760972840419262186455138570355497481557895860064258038306587625302704819756349045289497807581789385957308551559167008663450983961703425530213117531652889383941752436296140664143358756431233938049712226400012431437778930409587973340529074169525432340850238964800903550274866102666640061782224539744299403441383139027066476367860221746676566828392408991920729172786364449133421743441398063602173291040452158941249220861224049776306304136822420349945314389923833500300121737846040796109201810189680434387473958435145120884461171309919072738901026952804156401595142492754194579828315593042381092771276281438243809122773662383822051013416727014899780541299734028328412574356731709561630800037956233290527355777917930397917940957634465276691982965362859932070295250608162331314357192146143137763220622892148636929934306567510212179011431231437427088342625219280668706855286922521608289559978766902612141165168345483567148749746157752665623328718372457556781578483617168619767912346445416157420229626430093755570141763515951505359567576164052728057979278077746333675094462074211896936758150211220486321886965480205966790752857381446414460091612997381078983930828115125962529090464636087297277050177158544343388333409841500491656680875641677098307870716504892178370027578093843833379067055791002701194664109119017126842481364129143435404072614614495013695723615469718410921384022036900798489075726525549710589483925677563517668612720575642021626283819866411793486102736859326883538265957925934390951379502661278352768978757240712414398724429114940178417296483742455163780737687293790572103697622998830879829398215523098592057017474694349213445833275756186092875226839112598003049955488131622730860651321836479575689378268770599998059955625821508820877124459863800330724346616710201929094641596252122023851802215317002681101102760755894652963437096780588038527844149486155028570015125753394496763383555119105204399772342464970273697112180913012909210525673306779777237754802594880597510558353425519234841373951876181698703982413439210137025780507484802042545194295721393469215855707568268870731280933326380144522502569761709045129179193074794717516180626571331603319098959429394287111992062857560961280988001318422146084543729243691640578686641528532373925333727437181585051167762876084291159192028816135240704028634745910053648996348067781469621415163548322376346565206829229876470763636422784145413423552686166681555220772447283133012863146776366152778677089767148688944565839076799740074731619079305301796679221529916805553731691796288450192954257544528920499209715337296726783873572570094350645494574326815886147093348930220391714273780540628098271510186965616103915787129733617108644076952363208339429585152748915454261527101609078622288753602183899842995529145145369031833519148982782099612660639488934112900506158848065040752968682785509294092602345561660852600598032470801350429345824773274417885832619505936210064356942340183661356366961375497504964119324346865791258747817986975511314957913886095008618670704342714454975004614075615906841023761805519839087452961825454663231298921913103997080995628797163174959124636949094798940558925108512028860514484490738507423530613957214986528988821572554658867699568551727144154406932025417228584576625123762091746274333852252764390375341630699391397622014116790996130652059664371940756163910029515203142501422911533271600863933330338439280455880032801769919814792074342110391373824763412191485087854395904175080772722983633232341405800074742286029414296930114595402845307082176607392282013139443403343174625638938718208940795002540384989094586233331666467380335706001954983256973990511026572908854843531532615470558412569475185973437920734674929107216257333207137459060963620943962927802060030215365956417816311293147874585725953418260297364561918594537169660162482890664767186463331643348833605584440500740630498445477406693791951667133268567014159767244548893201285183367041327693405478176643689677352881404199260714134649810155551745088951092919111916206036195393620447678204590275403480468440526255470039554282352935418744013343876325558154443423753542248706707289706939921291548259379669612943906793604920944149742469556768057502060839944768739747356551046670111217671476355452552740449046578727294588992696096415324273757894412146611705148866562)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37193104116044647141892,33650104160455031427590,25962752060549764298607202233389576,25475914766626949163754738743677450,2357267558304590876233798455822,308312391481982579375968784,301058836456188620449813012,24989077542822864908519858592584224,70456386216624323759461067773664432676,111946928684,372358007887384040822149678,115170382386,94768239155,2436495720376259463445487063604,297423351269384840449135158,3050356800613450082208637424185,23041411585044945912668983036088890,1938453072505124126963317885601132298506812,30506011840789780536677421177147966,4129908215306549972306515071551,479948568225676996370371137,297423793991242607867564618,479958604479581744309408350,70457359891139638563532955323616924257,110873776738,86177714787,3179163011875464010202855445092,696975387951878086046353748768250269405797,3060266366442401038075685769830,115168023144,116242682485,3773381483992360453135567295094,308312981777792938081489528,302259497341767518455140985,115168154234,37635771961429442105980,2436495720376259463440117633663,3723878398533908688737902826114,116242879107,28558900523671824005096054492926596,102283252357,3773352469772257303688145932934,115169989255,3773381488715303467134850044553,5709671416650001142840271284790201343992959629,4090301387899555467252322341518,85080734083956028483959120700346536592,3060318349957280364977865233041,77103986340849304360926141043612717715,3367345621852282965716307153556,285334240503053957112173205,24989077542822864962569651996103319,301050571432061101766021806,25962752060549764298616000473764605,696979375635865440794415236090395400508171,3763492480381408725488492254006,25962752089563983969367094224261944,3763492480381300654490599134009,3763492480381300654491941311290,111947453243,257527470516024240295744317,3050424501787622185336264856382,2476177510334501825987165655871,113020539712,110873252673,86177190722,295005647186089369313841987,253900692985116129179112261,305885979634683029876970312,571742174032912832430850755511723606807369,241814238730091270764696394,249922448552422044946299815446302036814,372366714822651027402134351,116241765200,5397335743342004957008384139956039195459457873,36749283289818937463636,23041728506159402222755220095013717,1399410587523450793362099353971231548150618,422945898414334594406784277962846387929892967378840201172387533661,34831632655246777520991,25475944477188039748974511996179296,3050424501049698372594478256994,111949288291,3733767407458171298338078069604,696981374102783355927101626065837685216102,83086648750900355681845256572353123176,287123632921345234632269049637967237995,189424401348636873194902144500269454193,696981372074324490308988527741520248083319,3733733552221550857218802979705,489630011036498777707058043,3723878399124258614864468775806,9317956058027188911068416241286539404453251273538647954310,32470161148251430589320,454574999821002989960434572,379620269776376397172642701,116241961870,3763492480381354750475570647951,114096771984,2436495720376259463439580763025,23909826915584906826643,33649779844097590301591,35420667275173707649945,36601258895891119215515,20284846164662158320711406885868446,23909718829193849738144,166172485690399667443894345174160053155,20284846158615905638880020959695782,383168100815253521239532163320635263188547134939370407,34684040540910610682793,33059484033738884518827,4540129834176254893,23909772878986988360622,32321614270791040504752,37191986873674107360178,256314707179050564649096115,25962752021863695313034906650055604,2436488466673677744489534002101,37191554706249824998327,34240472037204135482297,32026394321216353145787,470287197922664710911759293,459410703171527897864082367,3723878398533872701722326569920,25962752021863695313052498836493249,33060384698677232178115,270826834600862953365214148,6302385009644351162665795543258943300320470594682180506565,769334106953546433234470218015887804606790930587882438,6302385006356373946538659544452285142286778784430164972487,232516966667288713040245746586246152158603590773213423557832996377693881537480,93912854923506566947205841054801327621429688964041,769334106775140468987444722755276182612748245259949002,769334106507526084746798316578082608369355265722454987,6302385006721481719702425057566643594058296200226738705356,6302385009644484994364230893974013259490862239538603791309,769334106507449852190876240913126247112295273162773454,6302385002701950738287340763177064176655090824499828790223,6302385009644797226575081805638029823063735239314892559312,6302385006721481692473187048755201800416713410136018686931,6302385009644351162665797977445201347949412734328124642261,3763492480381408751883483222999,85080409446555291025279223808734008280,30108185147923100734425,32173968282603196322778,32174472685761461818331,34535655966782998516700,33945143970446965806045,34535439789602838221790,27451890065298370401247,34535655962384952005600,29517817271173190390753,31583672463447323907042,29517817253581004346339,30107896891158669956068,36750039967126250623973,36750112020318482076646,308303831273912288226481129,406215605132538870822867946,360275538129065881879253995,340930363831959589640279020,336094070185619924984599533,336094070185633119124132846,319167042423459685991584751,423142632912737698656752624,423142632894712303955416049,285340291935918021595534322,324003336069786156507730931,372364058473490014717514740,454574999821002981101966325,308303240906033340366492662,279289906697023172663088119,232516966586403935721652841454623593432904421371308031217556104856708227961855]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 4008538453806837055748276196020826961253246957048519530738161034321215618303606020508207117455261695285614890882577412913909317172592306382768283074516318520759185919218725752840730950951777763866878224404467884427171627870709548193102236331653708626797092095614642689516593044762744330146366983268934790730703193494678817245051457996851552872907440583614918621965882764310924859831421426611247495382284321804152109951543935012856499364551889849660970764349092913668136420024529165341306698755097028941002875197760584615262914396345857216433879491227741951269615383495796260645251690205858173872564554868262361366470310296069743975253384361700873835746368613950706211832520493081705457035037401369282796474787792938391785194510760081861217040957536997193097630504935036194790544740197275407542681275053429399318218745048935355914316971409460945338393831518585060853111958172132666450908692188791367911699405457909528213067516729833495253431097884846752274740154582015735361992345107068277040214664386734573447599103476040968261202648435924834867167709934604986626402907579421359749578920692256748603656270561664717554668690919779234631646643505934144787869278101910972237597225690220834575288239787489525980866828916513946470969006954880040172929175104092901548100589722698237864489475851063565225672649675227745577210563224182638228356041876918958696905476431511532874226674592319278820699494591771365403839544823685977953866093911024893974824612085103783932262572177545094846029199346260587729170855152050346639609753524990263259546279629862056217815282552907909779265670592375677199359585440323922879431027624596021469767480422329365755286975176156458307561365907284482427279128499257961710747587199192240414093524346040416642868127957352097874457232407193720310371298289587691229537462085948712239306206363863354273060863027689175375216724263379479235009370973937260706591817056599157803406913166082440311349416697336469178851785376755434636233849796979002121755619815590118659098128146613807429037547213887464880704860930811220605591876612221981782441222763468591708217322719287468337169990861193685061250195811044338638892986098707571740545495715684436197481723410139895593538901024836175217833745724476470108498475239558951640878733716856803013793572470142066588381508641851737889181543662645554594519469979771336794245922931889338906629033324998844217300120437745917165778295874335846739507638490509356865712394462710693333717161235850925608034092293826693964050803670330451800427238113474162223084015949746280557517009431813432126926235039215174061008212945351715135678729575666787077203037787121643786141855916803885321432491154743943015614649041329514902273499907887252809460482943731219148795392930442697218615471046384475243271231228233361543824701209062643676908190138159273643259686857388095415614348559202822474381669968871375104819158824775799644476666954230080643035947895772567303571755709479763543587566180043414990685442765461094320328743071597459858905781029472941906741433970593847247451750043814346854248779272666628475899316483489821337986204261830547381226254314339498465432347151275220955379799656599843269288537211385531327503780432696251844940848376804695629591451488668501051577366158081219398833491209369185069795023124021023719737412335199817189160254044980551622281450873883875939279736453101091813881756849573754871711500915224555880601510702392625203805057944432389132437939695510943379646505066865303645796090326549185292662566712896024391766866035688221325062207629282149484955396407849349437889035486351144009205280635890328798718)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [51629137975062012872392934012742506504750785621889716436505603,1267801729533547841065361478660,3723878398533908715125376586757,3109856503562975099229216084998,2476177509596668168808595821575,35049271596843900279592537636475912,696981374102595161235098419262847787504649,10385831787687244639828752843969552,493256788495342665231176721,493257378863210619048629266,4209138803052015969734732485652,115168220181,475112864947218479671546904,475123491568991181428036634,106578023451,106579530780,489619974782594029768021022,489630601404366731524510752,109799380001,109798790179,109798921252,769334106953546433234470218036439543540239626557887525,769334106953546433234470218026768136983322593160238118,769334106953546433234470218009843175508717784714351655,769334106953546433234470218046110950097156659955536936,769334106953546433234470218019514582065634818112001065,769334106953546433234470218021932433704864076461413418,769334106953546433234470218055782356654073693353186347,769334106953546433234470217984448797104837484884497452,6302385004163452381056780026342679626653020835743932519469,6302385004163630819694781795519937210727658505683487069230,6302385004163452381056780026045574017224529556571049956399,6302385004163452381056780269820726553301703390289395094576,769334106953546433234470217984453372113569137222915121,769334107221209824784365056189350937897467074401178674,6302385009279154159295324376710542227031365202926837339187,6302385004163452381056780026322872586024454746947500020789,6302385004163452381056780026124802179738793894164594168886,30255578934535570723895,34682797512225863111736,93912854798255404636768719817586520427971853849659,93912854798255403338555855899479650704559069631550,93912854798255404636630070533186557837183151936577,51629138002003699831833443708418741150517960821943043307246661,1198451700629332496592531133513,4169536812676645655879899419722,290167876593017188353741901,6302385000507869387036540117271130910770142024170606597201,24795342688717003560022,291385954105665107338073175,769334106775140468987444722795170734660031008025252952,308303093296032159240262749,2060145022143449308805405611102,2436534410725430145565474788450,3819512132756706404,2416735833167861145145346495589,2525695107773648276458404779110,2416739461273719756116578145383,6302385004163452304822231397939791211969616166972155663464,308312981777792936201655401,3464772797399404990419952850991242641664754268942890814640177264727146,3773396000105323926129932506219,422945898365294736368235785617901850612014775658882056357097149552,2525699944067294602927847085169,6302385006721660125664013627070345254266859160454078305395,249913038346299138246847887147439756406,302267467019816075650634874,279812878904908069674180437794372588670,27156778182317086839936,422945898169114350664933598631078098228162489320679007477386089603,2476164203885642158507327034500,25962752089563983969364895201006725,422945898120044554494623199767061746872036968768105044631381513353,6302385000507869376147504375801100079942154581955977319562,308312391481982578569745547,308312981921943310526551180,2436525944407211570107343934605,264782796933714012697236623,308303831273901288814613648,34978161647371867460753,2416739461273719729718365951122,167503012097160015910174668602534073492,295012731564508993519981717,2436488466673677744489534297238,290175256011325970941252761,166173297343346817027320409715485775002,85080734004727866412452671873484854427,696981374102783355927101626065837685740700,308312391481967185406956701,297428516934256593191146658,277154422952952319775224271699651990694,373576969906822835255121063,277153449070441320806481346283101099178,91546621099,77103986340849304360926145442464535724,2337483489923144791385045079213,253227345304788505297110627480798631088,31583672470044662273201,3763492480381300674281539540149,24989077562165678022353925388539062,10385831797359241744817104956593336,769334106507526086740640310255456417725065856142972090,37191933081186291553468,163513705180270131314024230653755331773,17769470778161000238398614088029375,32173968282603196486848,5174273840196140618334971227265175119138002113,3060299007143878265346250642627,34535493832798366831812,36306615475246240863430,82955769031,275660472618516384740185289,285334240448990937893737675,299847992103104139846980812,2337514919485481402737951380686,37191734672094974874832,26043881727984345999176293940335830,3050424501049698372588841571544,26043881727981984815934859117728990,4549874753373461475668332866597104210155803874,6302385010375280387284195509059310299195321504506976310499,1125473186273193690495435806302118689965776031868654824,117291216067217618419757989511375169434893341103356,51629138007990010493679434653661311689832960141087914066875646,2069121502376488532258625379062502541661441,6302385003798300011849792967362699849237966183932105757955,4107742508908418308,2436553755900015493231129433349,2297837972314715717163786212614,769334106507526084744283050190759463423428422515201287,51629137975062378024571558943515951348539712251978377249854728,166172485690398457189837095243128575242,422945898218124263994784377827226004118588785242350217409491539213,2436495720228595432264582239502,5397357526731373475494443725714463767805498640,295012731672674566862411025,3179170265873301733925773776146,83086567492464192736482687775843292436,32911838036754411623701,6302385002701950645710596106836068897694623539086129796374,2337507670653596706381431477528,3464772799408224725189684289246653833879384112946631752394716188939545,3464772797801262161002038955095702677156332088422807899582221387732256,85080409585200949090504828480282989865,265995560126495510560412970,297428516934256610371114283,2297893588806168727225953850668,1388516896887678726222996641882120607733040,422945898291684058726516669108344353858041889032314306981805331761,1350403942564537833399225782042702287705394,422945897874827309023961411289354201048377137422254458097313420595,51629137924161927921654089759002696897447427553058300978173238,27452052210267646137656,1350403944430539332438731522341208832808251,36455018197933184128317,93912854923506566947205841054801327621429688964415,34831632655242214118721,2436495720228595419067758449987,277154422952952319775224271699652515144,27009258248725089686858,3464772796595935995229222204582210861755201711161236024891337442497867,422945898414310645875267141658674490690488720868868263330450412879,35126023839124121130322,290163449374439493765731667,2357267556533577324573147829588,25962752021863400093072131648689493,1372184672503439754331684607323863545419101,286547741313379242513241445,28383418785918423290485241606820804980880849773916124219322797714381378919,295010370201167567220512104,34978918342278345528682,1372184672503469469728330842999769879418221,25962752060549764262578405214033263,2812770241374834219821772182902,10225193418219527299371861103900852836386578946086748231051,28042438110221288936845,3549179592655148431,4120019211105230403093096338832,680641837260320210849177688211651086849427,1361287663909043520254777381361671472125333,2476166622032429292946103637399,290167581445112009000981912,290167877673984457310770586,3464772800613698016514158470922074479647737685889379904225555633837470,769334106507526082085827058625763420894272818653336991,3464772797801335738752780472738504700587446907045741493623788906911136,295009779833293012843763105,337305357765055501694080418,37192905966481298560423,51629137993019848642619707941095044156997942502234572586915240,769334106507449849532176860428050681259593785586652585,85080734113695610434880810926968804780,85080734133492979066594167933251491250,34682725476627695343027,2416720116099134423836301366708,85080734113695610434880810926969329079,5709671415983439944463956223211635852524000696,259947093583189105867265466,3464772800613526338100369022195117137291038351803718858762762660517307,290175255524937218701301180,123626479682905264308842688850356737470,696981373615817302942164531988236096935360,290175846667452899757823426,19311171596153290128352630305920453,3464772796997670509287125126846627101312746784929098558144359227626952,291386101481408735602808266,290175255597023407560463819,1361292982525234388692270779564035243087310,229723062631075845329589712,301050571432054504695731665,36602375944750834128339,20852842772501821809555395412170196,207960034568794951560467925,2436487257009826217531498337751,3892234614885201898028365321689,4143813095423579610,273244834714925284021343707,3050424501049698372593137063389,696975390548056228293004827296912768931297,769334106507526084746554927662838788324267898707023330,4050661917871631396599383660004,3050424501049698372587767829989,18243686561005654557808087485114705637470836202,28383418782626409618852883598022569418848909341845496274563869520079787499,3423140386208716269,37193104124837518546415,304682365954746121257391601,3763488853161210035830299432435,51629137999007620850786195268864178687972814832330502371710452,31288920883831541241334,20365421138231644363140675460994552,6302385010741414021953671360926696650448281247555622180346,33059411797997385455100,34241282748907394602494,3763492480381408725489834431999]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4078079290986246656021850028634905742699492848623986685599010015288886090810100247118882285480811553721060493964024646647551587702778988173408286807901850421013074426508512200151481997577413076062601882913712452011517419578082205884226468295412242988082314963665751673057007181999776127556548824562893008006725979611609537633020226039981370365851903834588708239594013478570755585928433358281175854359095819007450482120722873233574775849881589782585823116261833322276622904567097158791524029356550864922215027492795422041442565619914660202569916039789890298625997381009597252893601084396013441389734702381237237773777337266946372218767304554939756604282213074348361363996425577633427373023872275261770341022677466664957477292279189562128579954375764491568127964360675198573972953399934224362671802956733489482070401778537548923970690590278045479331211727131664821452681536955144098451656266490307594018136046853949052297969367378599050247783890675358735822484543778825072039332176503367350272134426963894267298248981231348735468677583861486367941874746848633526382219816712917690873453939653910349272754407000848702728839286902831537289776963823189044370004573922250905162738163300175652093901199361497536539758523819644879787607888676312072014959428647122488010382309748045397403561706897912177665966847684241172565282824229798405842277051469439166132278724592538808194459526245904318236863233520843705146071227498636870654940255995962107191984095414215423839636825408013755253817379782618985704389131429525034664557994218505253782878431197899020780212761700652626057901452600782143390930778874311180007009519740490553859468645741596264521338268093220372057077708966837728361814341448984696942950046749257236473191507693932032504899400090282582828772081999586174553732446476997473864334735230719373975522943947864900698995857950356656622298511337652349943287230712648367649612004753600610260012015576146721806183378082049282759632270291466118965997408700009901868443856376986315573884272824083119984639007848654422279623277582567752730778907716775839736943647047836669735454521120176617893438341566192172191651453806789410281626483113069776778490158449596750211657707570953993887359053846501271116811806862537901971553196103592655051444904623787852917607454972648215265995228291448973117101832069182690101322730812768227615721679519813057802223524850008267777595042495305997175394565253727759071281504183518709937887356507821685033485046869809649185154887726738778066728402311242583964577007744311282925184543018137080058553849824836759111367700579967377956381606386514674789748261388713703243088864965180003026742134105913057878204452359302365174297051856678036952151832610043124993637106531616480846174626913758151284380895213226621742418052023211343838572972733348835367479468923969868316033583115211181272497432173576964434044820389709752704497449721472434886699380873150917310038944030988025064803474409818803326751348006346385513642610316285657187665737030710304283468374809381343362395866271376354775960065960059362653605575585894313241179920994608828083196116707189530298300013671587298412112268565852480170065467845259011907955388883305469992270039942106021098427831102709480818883304845071772398660620394147359526700932000849639971497474729011776634017643382112879298091988389995575051620009089610768951695565279235633857249659418840870857466620894792945012658255250231308643199084269975036289226025517304603100656938802740747086736284779611673383135003724820533907945640346730593342238984941420150272106248715034740198230738501773242681129216179345127196588166102575705641613854334482011007103251057998311768583844157697384894226744351548937007302154623317646758575955185054875103883949048956046524982230070737303271598576733804949328651985569798483803357570365899841329851363290138117459458526299300)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [34535439789602838320640,85080409446566169586263853060223276547,295009779797257610433041925,33059303711606328694279,2387036148129485328603557598734,3050435381382074904257051629071,36749337333015270102544,81345353233,696981374102783336583550101968689448752658,3464772795390364636172619511991084869235455652915206851738907043599891,2466267935355065087440246281749,28558900518836120726619945607927318,25962752060549764298615998326019608,2456268905473147156973986944537,3423138174298002970,6302385000507869321697673370485529946328204409432076883484,3763492480381156539303864473117,2387032521352044518912463148574,2387032521352242679496432883231,2416735833167915194939288622624,4288379048182855850182652728865,308303093242002159461766690,297423351251352848142472739,64481527938966921497869624522338571712732813491945415402264117,3050406367162404153156858975800,3464772800412953381580064969041479639819589294983970902582115798259258,3050387024349290319090063021627,3050387024349290319090063152701,203121970107112593835693630,2476177510334501924960393041471,262368634679266714182948420,2476167837747515523384649160261,19554233678300153756698561294374470,2416724952687964710671736804935,2436557382677474330519436203592,297423794045288006176937546,2476149696628070683185024570956,2545510615752423673768933987918,188755243625473333767035448267299755601,3377203194720630711663431947858,34979170576848733148755,166173459780896683008791194393155671638,31288416254140858668631,362686601186334227162306137,6302385009644484967134992885162571465849279449447883773531,422945898487879411302889529806473764344289098849595043502277695072,302267762492004611255801441,35049241881443712377145271124760162,2377054043947056028433671001700,256318840042486368486102629,85080490189924980418096507144166086246,34535601934582855079528,36158464879360094443114,2387036154918913922263687665263,3723878398533872664338930374258,459410703171492704633394804,3179184781248305345582339823224,478752777568851908727477885,6302385006721303286509604961726890255325416291836856538754,2476109802076023411421133739652,33060384707474399073929,232516966653812032322747627298675330126205667795645262764830626242289455765133,223678285760603619496564367,3763492480380742148762907874960,36601078573765005842068,243021246520722781740603030,2525620149502224840573638121112,20284826335851861729320266833139365,1677071026637140626737794814378508892804803,1350399949444092111796741794921110823540461,2525699947904559654834551887598,27585225980556892053241351174395631,32616690140372225660657,4119970844478589502987329738485,11062509097488693951017125307846814380531062519,33945143977044304172792,34535439789602838386425,3060255481682175350000681490170,270824768637645866464057083,3297028587833333502,769334107711771760678536230463717840486752578295469823,4594082886394812160,29518339688731844581121,37635645810052944598786,6302385006721660098437433749771505909907638233653652133635,769334107265816763022853596790972475187298728112199429,37634654936757100844806,6302385006721570922683216989559022108509585207165786691337,6302385000507869321691691438856305751866728798715789612810,37634745028553745962763,51629137990031078418796908931011214934408811071587494050830092,459410703171512495842432781,308308554216915279507199758,276876482798848542256011023,297430878387744801109088016,372357417537512892522469137,284131661318247369256572697,291385954105702490733385500,459410703171527889005483807,259946208121428378947196707,308311652477198167364376358,1267801730861713414372449490727,422945898169099384887944208385705893207541932400355865486930384680,2169124850849731419436969727785,3050430545678742395942117087018,51629137999007620850769861715170437875554491787819059319314219,51629137924166678114300195477002981242186614304985479713298222,4129922732009214690340228732719,165508358440621089360786937761269815088,2990941722028486155076035450674,1267792054142494204109090363189,33831970449157917228006705197618998,3464772798805819156938294617670887704614832444124841967718799774750519,33832327020622881016240913838643000,10385792185693475230774514389129017,422945898071004700840713516460769909828216157022191691241385531194,10385831800987052239343518724790075,15091123008167146522075523541243708,10385792168770284373316627180754750,10385792185695245956060604315506496,10385831803401509677656611004127041,19960169089388443691848181800867650,83086161774936595842370646887915394883,166172810535768285987940306368754325316,169496691514600756586147933799960254277,85080734083962073113039159651401111366,67131287827721168169719828957738571591,61151628056164430698994070552520234826,85080409288071160260177547784528467787,14317775398827192630992840816747663542198671180,1248192555934793988723529972610682611881254232887859021,305890702577699229794441038,305892915610443749014705999,1513751430541174545852814803291833765074769,276871612173775768615229267,28383418780982512171233397882609895869767975209084428009584806317987370845,422945897997453898000258219659254086923788356112959318286574458720,28383418772753382274919657014498371933806573725595488657006558973615052641,305886274782577213576648547,1881890118967272017599482238820,281713808976379604833343336,422945898120044559610012800236610417308164441477120390744717039466,1743228743095197694121862141804,6302385002336709171538097306008951206362143990031938656109,280504588657422124186736494,25962752021863695295038106232690543,299839283726515924628969329,308312981921837736203884403,290167877169581299045275508,1822460533715320677875035838326,422945898169114350664933598631078098257883930595904665737537427320,372367009952535204732901242,3464772799408224725190049798536681000982825448691590588899097410705277,2525695107773648283055474546558,308311653576219420471170944,1399410589795486789484453142734697555498883,1238086333625308026694462642062,1842265156787323341012868405135,285340734711847580704872336,30911541116865416832086569659438993,696981374102545613409348063619647491839891,276871169560024181851690900,422945898487879412033863579179052401290408112488606855223778908053,160191284663678515975019082395018631063,383169560621908991149091840032848311675872798493054873,37634727007558166058906,2386996251363792715008245798811,3050424501787622185336264333213,6302385011106165010430142504382597884756895346125865654175,2218597719509165467968665032608,32322569069099636365217,299838396859524362634794914,33059411971728812840871,210377886208024208030078888,210377887631196877067917225,28558900518836120726630953609336746,22433835080338885351340,290175255597014609049982893,51629137924160466018603344617189092195556304805025013061031855,23319422911065019684785,163512407106055497606972960848680130482,308312981777786339131889587,308310915688318925056415669,291385954105731089848113080,2139381647728746745968543930298,5709671387402847277358333035455413774404753341,28383418759586934403843812494422762825503661462739412256767637207536015296,51629137999007620850601072355851901478250933336195910064838593,297422760703314519340652483,2466199027616472814692344633284,423142632894712304760723397,422945898487909343952816126893275470872899264222073054402786006983,299847992103141523242325960,6302385011106789453077762232579367218445230970492448315338,3109856503267827194048520460235,2981114375553048459934852585420,3496097423040212474247213225933,20203132144792725090142870560937935,51629137972071414923811990376931949984498893273618171107907538,37931100034753611798483,85080734143383198392956350007671035860,2812672312627556874104831580118,10385237518433897963886807018215389,11374398297727192418822830281007616504455600114,37272529399925064834740603820834015871650477774835,383169926800145151021923794336360454714319733506021375]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 9343508999674581454193925310269692819164164410816286304627992260830683942062363229656164199147255785936689407436249643763866552058046329047022927058912639836871066646283894537232695406037571799174107107860519418456051291747077432953732381746051558056047149924035479947567450365760862792033798260821667643848327888631434499243186765530402432073217580555253091027426097146136768399836494066472462682432614853156805244927796422533953694966192511980808286802947087836158728164771104004454057588237982145956491979669879766655369147936803262659124633261804213782718638114109755648073874918701821806377462116492371684247666364628965667069666463639087081833639308629050802372258824148947546404848462101784325551443660791241820058491044634133166144193369367783080852012743920175247554417323615431118986960516671483947446817546099975919640879859226754724478775792320663074441527769939675049282920267755525690146289527802290619329265234255395542728821418684183042409698620849331159673800610570488392346357499388550151967596364982153289510293999185058763271690540110977711052313535340215255073638669059386564810642077373810637476614579303590256814795140758280983058768455384186397044173275965921121189644020225198931407356617196045743574863228396799512161660245574185722470499287885998775098709066317089491672035066324579429311772583811218128164127352289072918249657788208467030474130992511187857574463912393099749312293123503202257879270850844205144233998104435569359224102641393577775969104045071053547022547264312472316993292702629492296056065061987375468240798338446740679744323063141576721938769154013590983138655368615099344567937421245550330829225732250343495349806669199507989406822409759089262942806860999353343333261561767357382346075452299778236976142812515168469749294044149391225267632224803421020378465561481059497405735271948476882946654771643840940924176982741331576411675206296486610190771640553351865926045542083856644501024848229963464391237030191970976380924347096657494304132830329151799941504354340963564606913002736314724095987173659598744696065005928331524341349418306841221667283528568546421307839216917684895531174447832510561878754892984345181470481721431750055401934993505044479023830672708811044797220697714643721671122405435611739719341864709833926534496731248504443373941887340158794806018334116332811037953000793147484244254102195629590881148496871247197821072647768310486550975225780605352761414571432869977732480033930341594610139814779404062650932692470001600369310110219851812549900079750158396542690137853846864159980736504889358842160812467179973934655193267254429531199143262191301290256184425651937061375488784948729996832374923537815598191216958795713168273228997437608679068003116710726885773972155146479232535680096538139005816665331546711336754485992359160645445392469755816569040719452249541279722668946227852571807242381144610527096643805776681414438020979384086998988165508360955060673737240630984288979058352550178042230172164098322908461116453452270136859813990972838322179124283811799875159759016623404970222905348478093151947863395576372590526318998173485350258305195691084992816480377308117116869994921394629302994004342185953784289098323559733768853306807341354933456945991114529281023957918764669036036081852446911378663005204291602435984362658825455755806831156148107238105671906716653545618159578805930349745499573698688106668293348825626759346700463617263298829005695551422150724412455970949292143882338130615575398049647132672544290479392078811053751292124540498955507703434334151351144836573204758065991124736193994654248466900451530043326649907850482802766300321575624897179005389937130132411047652158759421046920916161057364018645047162867849829381721978)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1388518230497150359338124037827282993125431,2525699947904559663630645041224,151133585647605209121986633,3464772800412413781501385251976381476806464520450132172273190486054990,3763488853161210035821708482663,4278471909355921905637561997419,11463971532990161223399709433238224552285542608,6302385006721570922683216989559019690657945977907437279441,2060155902623273661480957253844,291386249379697466413455573,3464772801215882887446903744413039801840203302052395909862511128516824,301050571432061099081242841,301049538324314381729175770,85080409377227021309897257387905947886,85080409446566170472139975737039689968,3723878398533872686337485445363,3464772799408371859731403444081847913348849436674204467234890838874358,3109815400085126236027799640312,3050387024349236269293706844410,2773169452988929417928004311295,37339579100177643247872,2198841455831238706829390715139,270822702007711306288634116,310731571556882354256746757,28383418739838469186152674991549890231312380550495782685855708326454761738,696978715322154330954464206320450073663756,6302385011106298869350503162484198971079600606967329888525,28383418739832642638064395052697099409715241692555116708811522221367499022,78947133809223405155124554231309425440242094103036391428593935,78143664787093910017353573185138844138980992606144995010943248,80554071853482395430666516323650588042764297096819184263895313,81357540875611890568437497369821169344025398593710580681546002,81960142642209011921765733157775786971167107038427843677559059,79549735575820526508452790019264043067383802547753654424606996,81357540875611890568437497373147850995221280915759296364321045,78947133809223405155124554234636107091437976425085107111368982,82161009897741385706208478415991750645286500090601977099196695,79750602831352900292895535277480006741503195599927787846244632,35450834009911725339155426880742222785791339000153297349510633374945057049,25317308780804598435620090259825070521056156787663223260035458168894182210793784940826,78947133809223405155124562875105015998338001360805537025792283,28383418739832642638064396514377142704864860872942066917083342889908574492,82161009897741385706208478418912536486173033271001869482924317,45169180348130088498223941167391287681141884810244618168641860553322731807,28383418739832642638064396514912425930491239540567535804895173967928826144,79549735575820526508452797330504678870245497151566693834594593,1531978881757593747916628846464758120967983985843539973001389328217201079174548715393589123365,1904778988066480200852286531089768872292666265030123722777704188937839034058873126,25475914766626949163748141673912615,422945898120044546820802836356572346217805267272860024467574233384,295005647258153567938287913,25962752060549764244564007510251819,26043881727983313431868128942266694,308303093241988962637879623,422945897874722539451587877969186383655903783935820306950501701985,28383418759586934403846808207403876395920606934320160875592569589943146853,2337514919485463383940321646988,33102090922442304257551995165153677,422945897874737508151981929074661648717387752015248836564869880208,2525685431496448285460955175321,1916702915783829464412121803398435084114359,159656362837011752737683083585588806218214899598356691538778552699669360864312903304681943,19959772940112653673016272932674010,2525695102903041231291102730726,10385792160306032856728919042071015,308312980876996044913449448,769334107801040088979468630761656382382856145185184235,631625222361400860412625312357990850501100,85080409585215458709097398054878616051,82161009897741385706208478415991750658585569550085036370500085,297423351251339651318585846,32765309057824266590712,17525824359297684404573137770519033,1904778989392168277085078263344796575033790923066476769058889029227595505572157946,2139417916241367077379289291260,33059159596418252839422,3464772800412953381579333950559426627285659599984853552102866846390783]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 195957239803803982657996017527755719319911920298056766995229621304428618467187891208675775804489857787730112428565436563826820982938655586900383727710279509591946656660201477062741945474222004520432331467300097253250142340271221263083917168884566388461557367731782308669809136580405293037603285186941612118325597753316467961589905349181725005316860105060758654040606097918476134831436452992584557034967676698422476010579475465127978620811392536785780271644381273465080389767200073509086433432598010116370232396889091294349802600241536851080626251803737575282394944776082173326357487760015753275017448980186399016006479236654661164060817777955154818931232435777199917693242273732862313831793832673290106463781189200405133446106697037404975241813473268189792027940522823009112193880874534722331273518090974823802016787660649169211826534786100126127124152134996947755131434538525639321029689403956196436164705063742958081669435516003517833473986695501147345884755307299057735636624609357753100818496106214257369253887258360214248443325443092546742465351771055055345283853006458251363089121332758178160371432405433488522606516687810270918171313022370802903917419938870977209904408928068350562171215141397707775605087228352101516483672986735127357443872720080840578102525119014134542640790798650605544398430683875557656294287680554859338844837259336565122208625827675457848743155663350617663330791176571231683337604334517479499538261023638231376190508354349623594646579169095987258233993345634512903513099644211436012008004226163172044585346824907436921061312965118096924047069619083743763198280929208350721703417950683790716802572364221911385824560935875781489071867816811909842560669568331804604389223768318005944968907353967282602817127998083461021336796925520658446899369382536619273740118120643034239357611343026055242125445021395381397054872985621828909778433842136840447395514262343161610404363326674565741330584108595427260545279956401565685266015403237894699825567952295841634881054926929018241874544105599960004876562976927897353341009123113949229338717122082186345348771633864883830221854683879923289410882087924871537179070877435292755908939759564388436277771075694334757754195033925508523007381168192054787039297399341559222505356658028706274753728365187546068034784370570561655509603709918511380539443797267890148757688254651768959740166594283689326903336601536706376524417130293869361988064352650037643616110431936749072488649982446739047143409113047135363670895533187636254919188748900736325546121009935050919726935844717857629023715096748405244984178175898926465107657332002206272824675652700571907327701343438335134713060273426743535617997152465772576565669165384655568778556813703928039790440493960111963490707785683143241754856189528854041369393818679924258548645920604300105297585195572150049945542657643312492505364579872494057591468997324746635837264712179619344332676310525128672838807026979597899783240184199354795883584921554036051860254828800626638518425168630504113056495951325018136420699760640706779205506673160646481679567801529220030544961603349867829920253555058457680292580958618659629879674090812141573970834255584583390397638946910166074400)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629137999011639980141853270109718630072686016839274772470276,2466273990020326920764349258245,1822460534305670535827316447750,31732093114755835894279,411052931922660649335396872,249919852403992777532035183638330776102,1822468994720084232015351913064,3464772795389726884529345009888856605757752405147710952656958526724714,422945897874812335573999396322454274951469321937833490460393249435,4040782583748739252703300098790,290413232209196853978312202179205443515023977433538564901384355436130266716910,10385792160306032874743317551553264,213351479115639299944514897552012352248,6253129618110706949304172128892726429389732456125617019650,28558900518836120564490359022721829,9735181009686633336535099521176758635437401806632615353127,51629137924171427682334855576460862140810987532435643142413097,422945898291684058725356872457697021604068728492530849953323326253,3549170796561996590,2129479336930903436314551294770,37634672962157171415859,6302385006721749301415570795575402561749536609675879815988,769334107801040088979062883477560692622067637018336053,19148892559434359068941996992371510,3464772795389726884529345009888856605757752405147710952656960405838647,3464772797801262161002039534991301089142823985376204720118965797296952,37635321559668350360377,422945898169099384887944208388363456584922317501287024143767608123,85080734133488140559410610212701117253,299846661991678889352403782,2337507670653596743769121790793,631603954388920033909855359428586725710666,2297839180797813474023931681611,18421700565165500312196900035183871742348696407,70273941068592898338779074792898289015303708704211562768963646848367555252727337087164115865169435486,3179184781838457049551477840736,212792345033652725940263777,85080733895756500629881883407323929449,3763488853161210035821440047978,3464772800412953321710013986907529883115274047912383957523137190337390,37635645818847963880304,46773628212513748399704158986458145880950144899954,2525695111019770718121760627571,20284291498607521620078488072297333,422945898169099384887988973220944078231913882783380936645969615734,261155133400569264143506295,526857098021566917632352698987930199820632818757344128,28383418780978493550939776426842047520833265228900606755302283337100336001,20852842771290977060072776491047812,280496766211048181567101903,33059303885337755950034,1339510918976751834258483994664967983078357,3464772798604902822624438188844607364095478632172216014042993785740249,28383418739832642638103309726935651186595512598559856949723812212804623322,1881890118967272017603240434651,6302385009644484967114389526709381834538034022586885512158,28383418780982914101903890032618894539548102791380988632679546000690289633,2297839181240535331790813043682,232516966316709008491342313284152936147092901367952192519938687892525418683366,3090491794531811332473155549295055843735193570428270224954974828450154760638766066,18700092866660708787800673139707486197589999812384861445045732683191195684543972711423]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 84251062264235963022347572745476115645544597584199923914261025552375844721791575818012332845427894086419618805827388421747744626891401122442988529004909860511636299814413630861636920632664006361244457318156476435334293861981944038346476792149103665924002922206058597560391263266848395082494561180375951844015945416008838965616919759051138172977409531055077764214062871405164164471413898151966950859768667690196218946836283088334117787906719879682235926911466592630533015132659960281398161440518012415016443172169509263157145567521969273195457819225277865666820831730451034117854278388938419512163046823608629027981056113492111749055778688996534532540023936582264115556437050127301078590329345580689197341545008139041365825382696234554826105607810870706184856613230119593852785980703471180634607643302379737861868239596928056536983239700405651044477190908386966433531353208579603048227389523485958336594198213425517385638662284661257435807446218009624150925803121103556562500117042847406399965742364806908140422121421277906127375579374510662381126095247202342315169330724117179336806178205641981103096299980563836878396582358213122600683163819532141953998722588601887698801151386931713541278819486911771810945320568504829896910176631799284385061236773707786899233442139251181383011327677596141874672038885646843695370443347127403859986012162074705112225853893727259883663258307277010572760099437645269676427232645104842568272875801762479615856283770857574639109209423110303290670860882351228510749672629604772474328329656467746376153430191242279575520207777841920223541476669149117385737143882682694063818154034090755019318932300106477980274170191083816204065026929136185044118726532822390568543196028519860877966780630609688442599070275569087365593383616742709778329622345578625830582900441579184339082928512942564822713849476468860622813602646731625086472229790559233776648890618977216521114741216980349671198450333471221284606721499673497567206603792080154237426413476869346452925660112341493064825270090383810095027801986587647439782343466586290266262467259882406161024800295405475064701625823845323699382236083244714351808671042785029976060998453203875384041061047967950316716023495570432184022657969356390883947711886139834021838197027647613671130247505168070464680967865911309051557399274250398793371020425653826451519009591628834376866566978270889433630194829039621721753805422253535644338358403315218765070423355086035152095483355374875209670305045643639724400369963092737000484434575204269360712911775149895741985262291672416850377387688884807092300817796393195073689117194811930318858695475287117481153131181405639198036225779882577680781344748158952681515573748690984938258453417614615434783602210461575501741434444970911260311281639066903960071735656342187507676380887172385183937898522616993184911905348805477020379007999180268353218363264661731544242391585768956965189184235450201504108727674545965897160726352465408843920083318445106547444677840416295593398788422900975556337189901911930893566994007339094311398232577768)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2282726180012293553198324357874448998550782157400761650215718722410952768270572544,1904778988066480200852286531116719694975537253939144823088835245596546003812686864,43403303841431721591673252410388406234798364423152233917508000529846803477,646734920165158135030780419072860534526546449288000188751580929046,127827554245535389325566782954024627658607979038821432600007447707468289830076863356902431,6302385009644083330466277056635452908217404270721310301235,304685907117057158766304308,304671740017608549830663221,6302385006355704673706299924852399552272894361009728166971,51629137972070318797594877911278715194694379451443706185292867,156867727846851209610860233000726568005,232516966478544401391031935958392384087133392615790627293177809680907950267462,3464772795389898709632960749365125896939425504284010400756595642244167,28383418780978493698062344063260723709153842490549046302195636199264001101,28383418780979699735362907563296187682082410694489995431066621571738016848,30830530399284500387288126004829268,28558900523671824005078462306884694,2139382854588404916952391392363,159522207951328068505512038824563448945,28383418776045395603120350522264122872282020656075472785922072209699806328,232516966545945913562754778724525389134851632080503591708995590234526343666812,15603949481100642579797563458605290434541952375267336056635030852380409443092515429546,1604554069186609381551642418361,85080733776914257448889284761886825659,3464772796595935995229222204582210861674072072746629343195548437355709,422945898169084407417826742128862807823277619613727805609767509219,6302385000507869338035879280745150458176969415520632610020,3464772800412904281841744347080048279350829734174213034637169685077234,51629137999008716976878080499609034031320908069741854817426675,422945898291719982072055924745903895133864151368151161528197750006,287133369458513521128449748148562959609,45169180348130088498223941167792701094715436026792261097549531058551332107,3120134569376564278501589721457279948145630699131394904127604367054131504202587413,232516966478536167439757528097495615072709360572079263985944914905277603421518,3486222926243858164775181655378,696981373615767788967370575634326090685780,85080733895780679736624040538289249642,15603949491958580791867526419796098901469484947064271220761209105704505912078061444517,14136475200579683564557762962677941619094102513156805390927357859388923307,3464772800613281037035220894939166197190482519848099923084247993064877,257528799204034895367740848,18700092866660708787797381126035859823334280180765129968786181179131658327197365771697,56248054853654852443983110341573520131987119062675777176935866,1904778988066480197561076230423782314820101140656105154815455985491001179675762110,18700092866660708787797381929406793257285949006460969700401543585935548306788813315521,3763492480381156550302202994114,19959990817558239554049214996291012,1904778990496609511495762190021324122021723350367514550711332230344024121391455687,4001157622749616465380998782408,2282726180012293553197922598831479687023765754445171374699646871938800579634208203,1263280360142152494913223698606759225335244,11748975860887866702034890370250457082191891310391982698903944891980393973813315011010332287245775,1531978881757593747916628846464758120967983986939889268343907506235033819676245636572791381456,15603949490148225118133785725187767474480733483740890364549192699085105540642691259858,1904778988066480200852286531089768872292655375329524836221356516318710402763660755,127827554060211042757688780905743710151200590336940682886364764825918056218217089496980954,84217731266095296152296860572008032723437432053128859220703661108649411083115154534757228218174709236,6972811476734784309936117437648678150283040321766615093732055340777339136150761786333454980524445111924497912,1904778990496676931111096298606220585215727284659369646846899955976516222040579583]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 6592248310471998810637595056736469259220419514721963512282167611363842788415631555195453967208370586644847540721392466030294224044578818580666814759727456843023584377931915390071523355043435247495496754380707082289079172022436851323739235649329654163595028480299815840049545418163074196382039046662348685193490738836544902402555649158708243231368906639772713020340483827058234884893732585019903109350986979931930282641002519475580177345698832994990838683672449871039175881247334583293210322733000217098235431812609563830844304299334476479286656912419674920287686715193615360726221100112900769555273471627896736748664518362104044920798626444642002552267229467420519969864163085697180589376500745512462277065694527983127821663759043494331324340024900552438843514171314688853250947193517562390914579965026098024598103753275084955020512324833702254609197250127846146768342791232730369752905966027565088566879660336933202902204165481850550759611749329154432010276687656229044318747210706479601949752057276301778098963637496254925065941747991149876349210891540217588471330812320214458023929847718508657465997706452932058742896853997123555493021425018968441673128019726977222793461242734355315812285433025608406818118237342813273531814701080966028638012714338753490748866052206852566460655488114701021595238817035374596851431521078441957809805200507625264671902298886976468118123812818698232044822970402778167961437668091907625526865388103103775024304853483262572426698148104750621775429656365329316181220752780289943890826750365782814500152726995005672703951564581531107625280678797718026950715407101088351127844154055913384770755031794789040231268257331918336014987464220755392710467777156608144149635507056321310294152929486029761593138782292498211383211121744472270434602269324080071789275298008585549424380723865160150532157950834822795330195936426498303170146452109243847167000212832606550686824024194348370206128334788823541105200926324181183077397290739870748214156167096594242574311136072746980552675707659332347387455597078473124392883042349513429908842524455722027332221246331351898815866669366533459815355399593149425613835724238946262813829252732954713582782002444894161695270101092241499914116010690666115352564911939656498958670856369679916301205857263974620608735686058421993809979053571845594770351113420989444158044209980221782512850592263568419021056047619818537113880961195052547400874314779789253696573628591375878905813720221546509483439392364622726398757501653426581896118702747038230800279464172013384607538268247161590234954170726500369021938583885219478920103766931650543002288442553405257576921730088152912810259767349437415822462272146688130353270558650777067364775117401569687480380000623858963565532480900616994081855246391065726394567614682115470131783197378502233251005697276222210880341023804044001796011044938123395094961705480763643774868876452842849577455676406874385168967783902118029210956037830280200928139296818286228964145178553848107608809645461664977608799534800499274630654660927055741656)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3464772795389726884529345411525526652599345278342159145782051481755295,270824916932271175287971488,302259054529800367040470692,265995560126486714467393190,1350403942564537838235371818403174439132843,2823706820929034818217247999835038904041259538387355060186592951993873892324351675,319176045011081186993545081,22828642209832328876856875729534209628329291898265157023120098296826827017788128960471,20690553704102861487131775561768925,422945898169084407417826742128862807823277619613781848805295955967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 408918788816614903030705304831489695154548336755624693771997645037405515685722508828409255206702458133380908539425252041713085719438715318580633849070014048606472630150955380024657720313753615438949210156081847622176518888729592563584531966090172409007597341540443999804581539812974180590206094423727199516251829224494953265932967781934656827339721782487247406706422808938829979583429080378427460242995019574956181018165128606878316944288646500819574268443674767954925314254969159103330854867493428162226696226903321361474884885650857833346505430901637010302043854982723361274863642459844742010984764084083577134514321107857614177425660046412108129816576475289990295984210421106449153315390579070855816617219901189708339066664634997110489669193323806006654008026369791060130652565021540057642749906870188194744761602711190542699246847381306785337935433740035404792897992480347200885486058804954194358020008758906576844166131982596388648105309663047691179250580177216526528107721538037672187762074104480495861591941217395316892029536586601846573261335224663270690588407407626670445700551962606136931393802509836490606587168249446359670052860975028978690615054029999397358934284438974540449893308775788847696669515312653632052077718509121826743373202725621787352842042381546079491986670754698751999418823353092384730365770583457521569385276233955519707208669166188274237935888537748117183612441323725542100928152956946001867489346512380439590975223432566551003555735714631419117018526962683790155870290681860269664534082785704474048245954862491006408337451877065395759505006768563654354299894323142841121041560279908414288738005235494931319850842119738817627519131646429814495957895418645949951518592594081550219585096785879950037763335437035743080283791877380779820321618207133627733954965179059085846693867683012174754829488347561797316842955279385352062006928167779555911659596327519652927077081864045513853501827892619477937917785729640758718128894926102094227570741852689175769401304183522909781676809248271469400518315727903390348840297581742242611221858578064482122982384127453274997694092711814332819881088677822082102836969322152687332384459169694411207312939149583356033896087923331051426167790867945503972758666007725351245287393269392980701091366810732507668511399196408645350917305395282493462579552576610942161841795530731639507441097717273675677810419059352042228254570756167386968604250669634930416501633244508340021208335711085163977014786769628124168960603670061034790231991130946770992896855127172893322333695693794641464013861656950900686500949134990424445936997864426313325341287245839361999230356104410338558380696658311664970998941826425995752887642971196739230574893156994560221345747726677300444554601919083670381267569986006079875047829885411602758075379392603475659997980)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51629137960093311452371428482527198220614943800495082937688064,459410260377588336681721870,2109697680940103650995024863250,1904778988066480200852286531119716139064286873452402592960211694317920345980608531,14118062570362919285086777915645972,51629137954107000344385295029755988426560604577462280831016983,696981374021465522821229679394197735481369,2282726180012293553197922598804540192539788697076862614836049409869130654965506074,769334107800974742136948103335874932111273664858464283,769334107801067311568416558554637762590662178475253788,769334107801001977353967738369652794666035278978654237,769334107801034644461192148462145278628348728726954014,35126762546024131371040,422945897874830297794988273294249564869549877763384487852318302241,31731696813386354171938,34831578539479455080484,51629137960095139756829127000208129954031197639501036074737701,264782354121709476276445222,287751354254497071139168295,308307963849053923833487400,301049538270257989645082665,51629137960095139756829127000532648507689624366284192095313962,308303093242002159461670955,259946060457416992473522220,285340291827831633759871021,425564321925098646422986798,51629137942134380314245424342872329677004317904185027002802223,422945898291725971305765728548848054911948831337870704040525865008,51629137948120691020589462506603399620898144866602651541741617,3367308141019678125708656025650,6302385006356373892065564047403940815015298476749938925619,422945898021964843167629663645289411825448247820230117150954528820,10385802025136883935279261779664949,10142205125085246017967721440157750,5513815960465098693630852193263283911856756851563048604687768079245367,3464772800412708146374565793883050571505009187212606001581238948634680,10385792168770284481455795869622329,26043881727983312981501561618964538,10385831803404314033122381105373243,3464772800412561002851917427160179160410450523017710051071740609470524,10142165521884764038231549381877821,10385831759877228674463770556145726,10385831774387289934847916773253183,85080734143377149040987331453011140672,3464772795389726890520772087420062002443319082563306113547422488797250,28383418739832642687146164940591396973494989586229351592625599236484046916,232516966316709008893101383189669051793538362349275672150072786880585479168069,2786699488504922958600692838077906448770665514924945925673839681168299392462168134,6302385009644618809727781700468776008152150481940215930952,422945898585923204033332237944390185320690801683243490093269164106,167502849996279049641658146160770850894,51629137999004331981338804387844991099376857521164817026424912,46493628164776627399045049584125140852334894814631182716188664256786538578,278653098146031927880605774014260756301421222310577604182878245836613379891284,290413232209196853978312202179205265092728835576279055683305037530118909796440,7850782543742163672717024169863427083123499098,297428516934256595875504219,295005499630151183516180572,85080734004689179900673186410368114783,1372184677047283867656652486919145144262752,221259253493999756571615329,3464772798604608460737104510674158946214912643199094441370073138602084,2545513032424336043826134098052,270825063713431874027036821,4468072241212072090,6302385009279154159295324376710532548688688398990572429501,6302385009644083335920100334696790972284812528091092918573,290164629966060217620406666,669752798192495387308341656812273738719636,2377054044537694143150382391708,51629137924163754798760643084309587074847488517796653337321927,422945898120044554494935502773263330271000854545919127332322189772,10385831787687245000189298854502861,51629137975059088218639874364932930907629681921771832177762770,51629138007983797104430455306225542819062105788580680505926102,232516966707695712302487422360488575415503623217110112589771908979143687840255]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 9674108284279553216857224456606356441772703505856757458927143475785195993475871773142908314183247897159658963989106463274317908965085525696621699719776230869108729747027174632813069490683823789318201274265374514359151987077744989641405113564771126937449906415787085834440128999636384775007530406644397524224575280247586492216504108505591752669161710248843265790915742911021088944456337865658700654008850102904982163169972347227446580865492734529780474971123274588665100422295537845607980172659730816626574896797438028365168230410895038805099426894262572348156417079623808124839430285601011821730247405704414392310635030521411411225005196936670888426000734561590868816333801447146512653377787434019400826597477585219563764357745028954790992737125157028524666672178609147106784119352439805464946220884099639831984643377207249332794983582733080954013180335114637315411734779145350979401627620410928967758284181671211105797278568807999115507599029497324854394221197155641363311802597417289493795756475194424618542760157023183645546941493005348955330284611172740613631905507256556301073422133425461585513217023995728575345647054859435747926371657053479733762977469657501619062079740708825023508256192853907835094905798857168867912308104899816748639272011512243643185642076141063993725150857683286157525091124978202166217508905731727174548876201092844741270544108676053621043978673240308079063538105745635740203558930505781306057336733886154327691734140593073188844507299100704981171628315981169046492744102011262550510613804963744330958070827793629761712957576046510553714019480972677573999561334236562091644418551023391279091598893784310147663578655771296069876616419717866237324665358426743537500195475703710893090355568175467722539839197142489155216034965201996326853217986593698124117203836069408719315795991892938923652984883330698540849081792309656128579322352682829872305044443361840113251822459319630140853861759738586805614079895801343972901531774925695927880762349106919974567210979755362115254052107304056945518769262081973766689598098412723518172826572439040376447676062985557289931092119860417876379163821071523049472703790154676329062820044859926138978574809570614143740760739930889715713680792887826815303463505127584609320571278856119497897559446859459258779093799653664854127765767484788904546197439495508808496982450756801117139723561435512053377421701421806791963742182580888049455033606834995283735507435455692874514859928000712466466660165897553814324119152457646566040441992047391863965928522007789962548439569728079869639702051117429871316712496737526553086178723084933599458793491710165981525655886420488078774934296616079075670325301856045031540821066336673243932735696878524458110456054247102315488018741680038623003625916081074294289013653963603445774971243995052603034129652702299973683517510730575381737320421376997053583861889681370075525542247948893920804770431410002619580833006189150688375923080317649632701333416533023599776524102587685321269456547993314498707417477616039815981709363322005619019002334080875298138381544445288754434290346463701827199931599067694747297025354429620919052297853231930898214642312553164582818218254795866891892189732316231351587328902006835688)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [22717259503954093552173531802116688,6302385000508270849458086314002635139053285726420091183703,151545622566535788097112253236117774936,1285060426521840917223159052494453521687134,769334107087350904425653956904996666289963862389072479,252573441568004149662038090118461301354,259947093583189105867465323,166173459780896683451999504693614682732,210374344433162057138315885,2297893584083135722607916261999,33797804220431612355184,299841053190673176907653746,2109692848188682590625582424692,3464772799408224725189683084859395179979800984317866571082529757897340,299849023030805142542394005,232516966316709008491023488350907306804358929433670197262917478292864951788244,2416744297419774144175472288471,2545513033014703918377827082968,2416739461273719729719708132059,6302385000508270849448781474346102942796828231944010375922,6302385000507869321691691682225389769605623536013764207347,232516966694215740777134324870082597033629003931107730219820177991562483901174,2139382855178916906694038692599,2981114375552940355938724455160,26043881732820639573445169344815867,1263279692931679371526087973231215791350526,6302385000509296847079400984666831934341865944035328172800,70273941133790981928364881522786169879306429562325651054338075927036732126149283872739811223399211798,10385831803403281015463050269532953,6302385008548715589181589818047430158649303930071675740954,28383418767817270509130555302663415150367046020467807916430689572760757025,422945898365258814118777982255573420068592061258678017662707999526,422945897874737508151981912741108036512341505773267679839995732778,27451890065298370503467,4558181610442859309,2386991415808124235677608485679,1677052415984866083584231499855657979257648,11374741344233143026665970424520516869722546995,422945897997453898000258148868558715406523712874906708936263377716,422945898169099384887944208382381930742539480473182483161207972662,167502525319324692124102191981284434745,1350403942564537838235371818387785034736442,148887491024146616430709257248028140349,2525699947904433569438148830014,22828264262640383184914801685265546119176550412983081319466918683593143022777749381954,31583672463447324009286,1361292982525184873510027553890273642750794,425574947808184233476793163,270826835195344703128052557,769334107711771760678455100810789187867808734836073294,31731822944967077962576,379619974628471217819820881,1047163324561425121730570137545013770894687186039829545425231050304714284648832544512771269467,6302385000508047841998789198891233161323417018109224985440,127827554223298784842795213358235105428944425424984962767456061707903995158421671341106020,3464772799408494459375403956794377725779258371748300782417830021604198,2047347418577496177410013833326671870894952,1219673034758115245201491925006835329770347,186110094013833078342154258689424597872,3464772796395068760659531958355256610517990468224468022037610025100152,19229834001948184766542715505779579,1548306998377046437316756406274713794796955964292178607608379985609220867374337351820614247299,310730538305150212678525828,6302385006721660125664013627070374268486529911554271257481,6302385006721660125664010787414173006371438676998678815626,232516966613363883192272497388820839593609137820546385125183133692312612152216,1904778989944375443938779810369673577361649452605801392564385403648173649362330615,232516966545944268058933082320516794062526818786238806628489948546055103489016,93181479624093173159436002139536754837605115438076,49419254876226742993947221110845740503541882473819293060572159]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 177231171187607800454995822110507996742310835872554014438131995968384439792933158767340658242657092799850255979555263271011606384810570478677504686823886121151817782673260761637556678270800771602966650904756912834208323651650633094018445134885841173605605349759113730211932001576628092839466540757672435021882057819948361611140282312632684290558832834930363045372801263524016387185268299136977878403794561025525214372813490230040785365341525383608086719145808551668426604101284742906392141695315931780373328977501811868446473246246856209957967334989836269199806830963696105361025884614741617962755416481407759705887990049955482747679351863887932218171277296323342673551950069810888478491006152371084276520561872109117139783511182472138336860585460709024877215477866287091711308728320732591224153597671423559562674498954049163290949668157200677861316187646435195342338550454867169469756403271319424294502418734207282199569941487545273357914227832566530752284976683910254080983308142021509642426711881747439307761105289641884041934485858172761232575175072108604756732800707221036926776643194637894934760514382685425765790359742756913939802801608471956422649242503830123145664827711238415614535335501525799835376171837560782830179371084145422309863165909893612641399455630090482589945313166816353762744898558430603008348972940699098413458355689275448689326979095789958156646861543386467495138823940574381829359592978981440026710635130262547583912847707061882183374115812434196266053919706760292947792852846259384465000838235619765646954838172777478476302069812550384575823433573127535057504568803323371687509946128136326150734018948600089469200267918161464308888297583688202657387178187498069063877966475332490592858172184242177842312196772933396058402381234645195975058204016261103635818634744832143463539732463037512630975733755520329692742876483357334402996803260820357759773208525747733931520891776930074754559961298996289445582018574075956528600976264452938860433894539585112070962920897788491256176756162674029371939984790484426653356401662636428632410661154592783481515558481693373251824467360291473924726662337042051261288860327326441507693829819819413703593032700933629198510458072757522713036904317380673810334192581366567708000110267434954714457254558295430885396248049287093352529301338290230129315730251033978760611039129935033949404276007324221773780931478688845620371018927896979074112930406219369910244288975947081019027689943014693405539634919394936464998971645095306502755934860367563262633980383623655409282523739901508881873121019306836152476192421518579506648941527976241562430778164217797734401971592432906103061753872991565745711890419318742844710258179774775564274518106011437487580978785567516481919765675682582773069693370048141806576986161501480741072565077681703881528294626259204443268425546787557770948863094754427756595803811494269207924363756813768819964663449453774121362252052054020115164091660525328587282286677131980247553203701585343191093708814636722153152995071406085214258898283987572377256683418350915967855164976207957748182122911539589322827077598741796571297247665080020089474799124807481926559939299167691293911924018701046798364)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [422945898291699028156278707543411042499688265117408634381825647800,233961328246978938381718503426056266964,35130401201400319294202562795316443,64313610598335804806897861999521176694530398430443,3464772798805598438664639029639521960679480050399670090543615305491910,1350381340495668826299552919253109888034247,1372183345871839920191896355824054595134922,92085665541178268581079768522129028600052677551573,227992844141242737385381224197896545423600498538568546076868299308460321646043,212694653929521725426691159793784595932,316485695103992763929776652700056081366670067966871762681573781546965292591557226315781233428118423287038130678310380,1026789483171226857166136579394525588339574694406797784335314994535916949423682888366973429247]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 253482174547840119888863285340970590134733717104303978116310399189221116896701789478778942629179704527522532204812355014193775631186538798007715713810839929576913605367240967224971044969455200756545027087670974352989356257871666582322246119192556409811239493853023488241420766720363554050295111428658348638193565316987932367687568667955468265300226793465111094790249857387231592311149725470010244039963703014257067158418262400339241662531695744373116020424037034876567174822681527071392057992801246077672389154147062567750421597824031399150209816885577035348593277754391229649973640618525966672850489052519167212849520989010699482025692650227668354290959766663515731901629374011044013069541991226213207262853315903316870271836993884294142715520124884014579856090594695993782408476218419990043384493352307348654620623571569331196535558933516912097631401402627175277274315758390323194081990764729002699355455581917500871399708476451089817490178487339658592186326918111257917510949839513439522863106197478403664390702341569670067949885859436952359681837217807075283986324963867988370107887826403247021144900490691600282113744252088297549858199410408652838588879839114243093780489516696685837241473325252076043475614357467470836434235485564219030734953585940209125955166254105006333251940135087373603536992010905263052500463737872889217140241428571089550794358147026728542785748560333490892634978383144833143363282556502893841373593812385951945694332986545233383987609624421112318200270813177538130429277802596384035867449754545003485164837836193531785708657647264297896013732812751689352874489024427570756054575918999386288129952878160619733149635101385482698189247874998163757008156148339441156670824597120950060726481339421871571691801642594974801899038649880758331877764170048457971786105337206585689588265701801493459582687040230611043872693754370776947405130915658343783821753822257042502809526765440819491654825748271048753110007323097967457530592568677765290617212231207056344872619734379794920185346650257549790058696211552694540302401410294285342321535876661472238460428752276895929503374389188212967633666954937869037492814830055713904769243095509100328051214928335015387612102659704964488843443994013798159795483307407777376012363971910255972656272913715100621790508822134554727253319669809238909910602229348531448162675083215574741011050034001468697644775511775563179496682322055521639609977767092525500056199087381392567433425339210849490676367547608455816722517019177505341041170046891611933706814920815292060419800511001908258596296386860742366338432138400090629797244065714409051594088040067582465472759449577749220664976995872160318081013575832819357786567097564444636169967822475080166920508341493274305025102126960621862486843607552183874064525276011753266765670752301357783478105885655308)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33945342142024709744162,32026880723170248697428,31140950614475461437013,10973240797101630572086985925557503430237103704,754365772113332400810656369302374285386460640052160116,3464772801015604194021900595885177843858512640123162621469009998948028,34535710009978527065874,299844891680778949317240647,51629137975060916522983240666920263527056943355860071184508761,51629137990031078418796908931011214945289143448119156623189850,6302385000509207502541142466452798368412277965778364311389,232516966545949204572457926366720133666899331823844756753938035815480002783130,11463971544289329958517815247994785459852715935,15603949495577304625218667570924922579788120189191431657278078015501798885171238184916,3464772798805475809081412368550073462300498293506628678126675157755887,11676261241147018430295172933964898234553687286213973531922109850027685765308008955324217991912505813929919696696561176321823447131793403,1047163324440075023069346995013594601143610359698590847482280301147659026192593311319597164543]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1756783470341595800117575245034636045326968812587945718034542421139676351204935785514000094166376394956720951721812015245349867374948296627395527143625096492460014107615784522797375207427629428401346712652046126292777997699180231686063156743197074994018462236371656578187901746523444195683827582249188325861793198707214198835933603216191838096087102769637000592346126898007673696666385625398132193641957240795812291881100536050238925364332665187535158927837747941218451697447657443620976934607840934148055543683601149321062676314786013001375908379907321968920706212283174891402979127727684231034797910105875325449085526034330156370265422909714548333672304762240376019407346044106573464758512597872104379282293469009399318757471654053170297084376331597801133528456914437477831726030859925062998180020619141392139691004228724296330056458218988664404656219815098780391456717230263784739346285932181812974322218621519182229653406515946855527776223362334341854212789723961982378000139656796723363839483246583799551986268561523637349869200705133061126485719057375804407976486702498744704246987478838750620421547912226299970554825847250553295076094067360395661895679706623141688366106968929203363454232526365464142672354235660754435174090923584003851307160177922823399775533298642308508160954194685826181731030490155915435258732731406432225639316046062545465285671562786614394463139512328552861015221780491394883941636081668839895975006610904615581147757233776538868205229931934501643112827811363289762382538598946741800449209896769893142725333481378753859401406527294843573855576714087951027240779965871683278797780855470635620260236745779775055192291130971486555845360369673039155657387139424326017574003267018225437066261946140809203209741523193646207928056939548793255475504243678946376033860070696628077779118950136934720573110047972417512024186476007156693219984643823072495808710861578942888443058443484471812424569663707379237991544033598728599217409521030240704756797441119747234868149661460109175151404084129327987035543702975119807496397818417996859057071029309256268524100896324336532617693291818321659183155749173878438275211713313201169882434285581023583831895650764719745229623332987351778706276903897063551319245515401546924586409680775936395650761035417139616617462528162815520391676951657134282124447906143386818411944347516774004017647385583431062994330722729637752991003833626671062960422220235572092079164028402800548419781782764830770129821190219955645692553838451297116755712092696783851523353156240936290442891623084235055511317836862786248127364463501216246479791043408138283681693479790600026287840236792331097294970943757652156938697824718523629974922520142412561828446820935481624365992971680405343323955178697402106862984475466661436722470083436970789175670457907003537366634226007990259476232539092042928)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51629137975059088218661659083853924108504409322815390827325568,46493628164782253276300656571576893517243717768390363368254666753147054225,316485695103997238497546208845552996944354192224339826063691184189450622027199814163995382393843138842500452230015151,270825064560115206143387825,682503002643188548241974171343595546871951171251513528,25317308780804598435620090259825082506101939563956987208724171408951960970032744442052,127827554060211042757688774321917307722749514661549945755959917166705970582316244602661061,127827554267747562398727099274366737950757631010207243427669236346670135515149301086857418,270824769051853881242331340,422945898291725966554457990745999940725993793892798803053493791015,252571494337839955330280902384207964460,1904778989944496763694362835067251394109146333689349308639993965837085452626995519,15603949470240605805381931262908167740143296637431965559257102711759125772415327742274,232516966545959077599409525765045336075173459169182267285218446692777955600762,1904778989944496763694362835067251394109119103789241646842359280614509880435190166,5675491719333771151892169991647570009429164727962259831038173556681117,20446887452809260599246772150741408,232516966545959077599948973175627118075124442710025848573842230193690722085320,3528933422746996672068286744771530994846198197566018015719936981180838610039048418305506308460837859775831190267029860369004445171923618302675271092329222416895]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 10914826195457311695924175312672370169819368419246298014047968858398359692680515758887923548958634221866291470096596165395022958555332971135081420137036833369563495511269883265447806596952736314498981993732690676342315637662189444735936091472007642156296956396258940533879423148521661617257790749428050935074084427725852546350054277848547610930360231432105229637416843898427997716854164313523464684906153614266844977460278708949309490760404974064241578050045810280483166342909687285933633699052818915966443374082762987913917071622919760823351869444623222895188910944477280822394084876521408223909805194516607339861789549305639805383070561543710377264759224521757952229134056923143487589403924497095974488790097549484731631574719015490157488072864493933181186050063192115153850593487433698325703855166665380202228884319543156021989811897385560049778607179868070809678592692624937997023771456595625220512938938791517774585573036261859746723478223817899386014189420971722064723765324881780512408923999506754367762676679390400871646845156477725735884198068637299133951437862072690498941144309862918306869706516885900970987503129965784239516253742114203077380635586728342781536359571395444699631058546144435941465232603034702258093137767208979967448941907296770263170081435069890905754405855596905696644692919251473581491579026041656409558449330804674133455115927474096656070539783785836539449619219864153593342923634303834213063630895488708369892776241398842636702001685539490203842292458173695747962924174319632657946666520541835522999044940369951166848907071041547955312841244070838090082087317631012970394903188235802935434851410429400651829206210500334982686446349819150840614398988125005413444568034988596762735020273908812066066127908914684028454106632806118742155979422667273392923665601737154943176465394505125506234607901512253448725762100960060562592138008457220813495472494168216610710428642530192534581235832171482964161389917106098263249204024139737805031691872471181219975349900655537146247921101953073542123300715066089609924781807154595475633593851376349307782982936345239092687781716954047186191768663267783008159136402284782720375201354742134967872850227149255456768248986982960477413633142623195622926833542146400050308161180233876600882057221062929635667803341095314794800326390579045801341618916279388224327866554753508118316751324757111777605137551986105756932954271261836222704553471539755697896400323422102540165954402639460865379217563337613761271212211607540877568259464653800165561741195359605672861759091293710400591603950074639868256789055934151494623989798921824143450260000788228627498712806170586999863653944174811969853085190717410056802585545574768542265768315519141343859597938520296681266909672990607417004367599202156356102105048065966513637448931480891917935858473879328159327603022122529)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [46773628212524385550025231023449312197206785272409,696981373615856914604979621026630468971099,51629137975064204901667235198486221817930554992654297032731396,51629137975059089601335086641211262637944611456788778256870149,6302385009644306561155460062234365785409469545196370701064,6302385008548715589181589818047441038981680461734248098569,422945898463371453442144028480421309014103847068313935294768261971,60065611789180269417506499646300764860606208926088575613807444,166173459780907564964967657078699666265,28383418739832642687146164940145147924015669954084881988904231507939502940,769334106507308278108615048207039494035748731390700392,3060294170850177880286506003305,51629137975063839749439599632960515910961967318503588306529130,1284127959085864535948227415447436523768090393555315568,3464772795390462706903019033435234844822754967138708455132107715292017,226096285172231957805476758,51629137924163754977221058491243894947517576663964052735568838,92085487135222667055214501431011973842359925976008,3090491794531811332473155549295052554865871403457547617488653758840220948493446089,232516966316709008491342340223647241680071738369933198420477691742292124314588,33832327020622881016240913838123997,769334106507308275450159324043143502222577366404606956,15603949481101857785979439555309229618457151171903937733044711656528995194059797474296,127827554252944273343729864224301202510399320821103097632488161274611957047587658580012030,162184964408029734010458413118400375807]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 975005430315376399463310092360572929404197714452183410117102149862352813365188906332026797980957104513572072580671795385861984918322663767997374528272777135889133514274453603452579942973289015266053416661278632105427948347960058948684772458244929502174321488675302438149402720919057767135325495282379804484557936890260578825015633781369582382633777680840443605908782492780924531532517389710612745428556930275407134518560598659917850223210303869103057424269267786617197752101275115644350607954969861942793487348315448693667716856046508394464145039488722985928894160047160386469235078011900146812332823886258531483462998248206741024873378955762592500808872921846451606344222404446132259419277496705441761166644336226259913075516389652345943961303544310363663019962649293134243803082206334521762251711649561142051095987832227309347405975083235796375165203853535664661123242267785916658563186054965503570035895696040597256942571657420300535891121146727161897146177587136363518545991067711098171356335265628665073539398044869221948865116845174422390328948077362030106735299260745328722980566476826853266188256172257682798234102757583648035898345657888780984900177753712368273107053735845284285153259807757449298462429718456985403846553278497644717151317143042885921255603942312174387235999415392637636461793305809553626670094473949306886947110216150414333600358707549741204033223710614687328376575669800347602629803387707164581672988593663494782559647757613933028894235253760770953211979866422792532895718768769356847578425025077266715150142657246777026946082259499613458188099578711233806107249888026203175518250214979972050245164111237712352494459762512835211647287574203330346754196422209768514349410226013603935229114101148279344706182510337658184994664435570221879224824802511452453380690619844145432386364358433032409418196947640546277857801061698161507729318597945507793491348430570939167588606325553945021084773755297419685720333690559298332327821902762527381275111929845643391933754452606173003617210338365793900814789621175385143078248840985194425051685187034272739690329198270911023128423813972508649135561114592801022983066285480177519819664929323264475383937230088354929347366382770171827806776704127326757993811630430213827123398300453704502917962154882802753565205382170652581597245954352388785568747980747261069812481874291582374497908763884564860826317111620821769976800057422030698669813522074514387546128006462230732435972500046334132644490453658674444629175533202180849719745609814101586186831549716398051480434048394052915831193323025949744418258810228175623589063593912144085556288834272545090923248295607403275693024494445544704411254357515856215700668584837307164278446479293040979830652916963945685353717839033713758970666290196340008947875715995801241928227470501189525898711315272442284326492802986994871264239344139438868551288)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3763488853013203726672420580393,422945897874749479311402586656267076031253473244112727418533227620,3464772795389726884534095425602307993894248179018042882002324306472041,6302385000508270849457421456318704895970630900450585390199,35450834009911725559999419271166101789529030494611832286782306498210868533,2379065198257740642611324867947665046403682130854294775872394140206848827194256757,14318407026049481629844376046253218470037204343,19489302104130503758009297130798611186193784985703070790522439410692354564727935774084,575684125767909794107809772976981966623637808156729898081005508257009552916595043837027103217578890374548,35450834009911725559999419271166101789529030781819967063268403334024703421,19489302104130614185950845779819210142287536767611276499021140547028714384090798665177,51629137936148068224874050333079830511096307798262090268683747,422945898561475115128691288290417625475986523680107748837691403748,2436534410725430152168987209189,4327494385975675131950896768656641454783611775399804027091266153917938,290413232209196854582311625666800286506014231769607191366508507240275783134707,842228240790120470008280559800128598053448182127458412271673265530726364347727312718160437430887056092671]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1404762017541498208716941335771714359541880787534478027197607669828829278341680157258380692670920625475356117518540292835717358998901796677085556003757712737662201174734691853163349699472411844811201810644266995163519997430406866435191884496750106029628096432732238382436488244493438640506431301532512857125587067602940031327127960686617268360223509026329353595408680374655601412954170650386403972918059646991386596301869033019087179495936708733084819357912181469774435424626087219157726022418190840712856889283580957488737547392214258639333526181127009933154618180230259446108025897192048614265514648417460206023880553848040749108890728609082018637151547394229678713254151290269317259502497425265559355454795779823440159591880570183607369571311321990575639045169369309342846394296646085059226894655600724584120372383553794808320896942255855340483401867410410927325968006982568955640013328384819772002637093344113218785597205692432614958342414393110403030282696325366480813835291853644399550405394850122707332404468498856272771464444024312017059411985986061470901916773840408485482191977728492089398184344418286210689748719844070027405019898495545823692860039205680897873991732995868694239104830515803530071814390722895477929020835524690670638031019430548603319740080148783868656952597370098804550279512288005669937688976401609092914890544195388981499320663603023309406723053435258458624358998260446228920326897292997070674765791348638631901934265658959590563063823443506975558688663010794186123359022310686217606800126930793039348745006389999891945608868367650395791968828116800612719265300294999194409932552363029796565783863235592790898680354896194520327789591726844115899745747190832394917772072853980687289182622038990476169361544841027531818328318124355116054998833643735459554670220322278844809223444492202473786213647730766900989294527284466901105454507050490454403173344192927369373624042343229493611852141346001182281788659489953112281324658082991528532150836996845154018776154944774886115407553788225486543096302623379814243451887478935550634283976546827467033545730229170644797028342856220680236873137713059265412036222987045888481974614728795783472029122069624197923144357803624745156884163044020051079216411231718885053588543308954220134702250240953382319984268796293409710695245908200451262238976279704491941119721820426483862442699811764351117207231475128996919442078833704842893490903304354745659991402653496594344717389836553551392600919876584596612420123674145462569989926554904222803853949140967516196649414599837174906347292469365457737952480361847158468959138096081081029757646093569965711894233914428049028929280579001218049020494467443645682046441835889263275145692498534466488038742622452863033383719964830274358521873329160517262777496177098045286244692138238676393084116658511022199770146656432210455270953841219522547345561118231694391539926936)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1388518230497209830032462206716756895018603,422945898585923194533348419023594295106397927731933137599405665932,20446392276790151813881690279816896,422945898463323551264255863351066213337718472709649426608362008263,51629137924163754798668064345405485295334690651210326897241908,2525623776427347999349089087286,2416744297419774144179230388023,51629138010978780762027508124047233046324862475688773310918459,37634745028553745444691,232516966316723829684081372462003405645518758008249820013613678502659849367402,46773449806549502104435078530350984275945426694030,6302385000508270849448781474346102942796756154558763151305,10385831774383895787981550281207755,769334106507357281426609521279854373181438408287039438,24502240263407897550874485151182799,2832502324618123503888059150290,3486193911581033170746695659476,51629138010981338389892837204154089494782115970973171192868821,3209062893910823131408486686946366583248923504688687961186728443923066000851775460,127827554060219191015408210090938956888871630247070701691841623319411425136021022249496575]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1062234006121042812325559792864787720455503196933549472067520543193543279697894882934894812182284839367917856169664261954347448639492599627243188351432878235957157673553599259457868140788152688041566611050183605988987709214321080153952018140839897053332144169939306030967118589328247720674104866109991720000246022712684926187082545539794662071494268264479960580816335672212586777378675496727227512351819411073879542408353022096817437217914363464144909028722209253933948685218305005100973646476565101641122612697131496341403831659197253813515026423690963624953135680133020206611087523155433901602128537968525324448639524502269503174973716553930078047501779733731201796160121833926389465490479410286211157831376363635738078723105596847147463082928948083720268951625579451456528955449306927992153789887242672498628360064830582851915948700920925339891886363140819720267003811543413654191117973202872911305791206455619954755646653646545098049865627558116770522604705034032939794732707967510047718865029182902880147059491880893926255327673400437696743398531612735635305511980065003553682787031721545317183361899338599343044633230793151412725719511698306078027134889117319280719147315492229537994968110310069196953110485186825804411169528107307292597412565276388182820319004440222809157663724388804426358931071372390736460749708451345272490463865697009373307967761871760005002609304594762777250323904583493052862903926775360516927410595558276471547034893635874085375277928292887009926380929981766349923222031145958009096483764992209154102975744216142051084242362222900215403421790974362940258467800470675807815204499568041407962856277420737763974299634033283559285352621223616002171352808173323681257633897145697553559928086392624486791319016462133035413236959301338024256564052926181013543347882470539032353269750929803849598051557556943199316056864037635887747149185326294373429190153725162776867584437037993933155419702103320365659304264343563745214091666175107947805468316966010840729409915949100448957384717147660917891593535031616512031428843405175092161709760874741418588318825293705281958263194312697396401949876363098344810165485168712799289919308605799634226727154873587498182426629754914709375764936088980234680943863103769486272945899541852368035210768129879299291401654958826759475612734561860637268871342209933354811404025032626977746002767232978183716875433360009060111741914842991644688157781553121953374569345032798524621052108172978049326892401561352240515988880290912777985923891984303702889128620699723171733131887693542451181369616372113980756104066179345180277110360977539224887491233652802351352034962141585785208600152322704156098184111346409274206230719616566889002925242089144290352295941222424002394809016980662329346934530100017357274041005044223835826885010433697833179666228863151165360952921845134554164515890971636332135203532)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [24989077562166415892116873770610721,51629137975059088218661659084016183385333622686206968837615734,3109852876785516261938224771219,28383418787565333575181464676755249754243912843007421101335820576482046101,422945897874749481504324195693624053557378251985729634466228252898,422945897874749479311804032736948419614880112475169792894390153443,304677644146900954252751076,34535439787401395220709,34535655960183509004518,28383418759586934501923527109705812613498994221732704433955222317496709351,422945897874749479311804032741602583581810853984012120752489672936,422945897874749479311268814856837848626413996745468560076346142953,422945897997444906840847146434589266926958757973372481536086946026,422945897997444906840847168218644141829736077011093492087632343275,422945898291722975227409058635746609296691107486971618988999487724,422945898291684050687097872582248192914288595323648768933775716589,422945897874749479311625681229180729934187469996479544124196696302,422945898291684050687097872586235876901643342942360190114616750319,422945898144564478764150980809871575698868607799297120606226395376,51629138010976953037552526951235799061926672761276466167984369,422945898585923194533616196783916492925494952447982299235975344370,422945897874749481504145757058282444183228894391067098823030386931,422945898193604336071948627258132803060244644548187365962125586676,422945897874749481504145724381204792860173313760100795586102341877,422945897874749481504145724387187535785781654288393364192441053430,422945897874749480773394905720406848688154322057348047304194437367,51629138010983165266939500832801844100823011324747741108547832,422945897874749479310688886576695263789108149234884443701160882425,51629138010980973014483504478424538573573936900218257209733370,422945897874749479311268814852183684659483255236626232218246623483,166172485690399667443894345171471872253,673062993082297434996181063730301031391008607441690395066801205503,653316938394442962490321433539612825331215777054087436706617897216,290175845820747581702451458,673062993082297434996181063730301031747549847784284777439835009284,290158726161244713561534725,34535601934582582522119,165508358440621080505503070465293562120,232516966316723829483042429533816529391012934287793419380753106894424929906953,28383418787560511976404985933522462808910226428939114041108875658453233930,167502849996206510107624234128409145611,79750602831352900694619315617628518717189425909922782801211661,232516966424616274105480795373751938343978384031643709373657596134920192700686,28383418772750970960505150991941767429753368009410156493591361640855417103,34978161645170424459536,1263279692931679371525645197321452721189137,270825063190952745406738707,127827554223298784842795213358235105428944425424984958779122977776353668318633727221477652,24989077518644200942274679784911127,36602159508052907962651,51629137942134380269486042925450337930610993577540141773140252,25962752094399687247816815367074078,3464772795389947734513162511250060427406208005501567269147037280416033,28383418739834451841131827292160478677121947971870756976345757458632945954,671417488524976228954026094547743681292114940030208079014438809891,651671433837121756448166464357055475232322109642605120654255501604,35450834009911725559999419271255332001553705579432016021006043339545293094,28383418739834451841131827292160500457852211422055908804855030368379744551,651671433837121756448166464357056367717748865616905857842526728488,232516966316723829482551935168805629536851455468031402332558913802005059121450,3464772795389947734513162600529277764809898364910230735254184713302316,290413232209196855787515242669392705859824478864049655257860540749626743533870,278653098146031929689808814504447840218479404827163638935037958092334002123056,232516966316723829482551929177378106050648401558496618491608172680946500383025,28383418739834451841131828023535843449322687405348238879284644909853618483,3090491794531811347293744999847031690417606226141026925386331538833499983503470901,3464772795389947734513162511320843811617753605180112506823844897403191,6302385011106298885687380088414331799689056156864018821433,2525685431496448285460685861179,34535439787402737398076,210377886208024209373016381,310731570818195258346189120,25962752060549764190501019967271238,748378731548155945006366071413098207939578939913449803,3050356800613450082207563690317,301049538270257990450393422,25962752021863400093065534578929999,33059411797997385593170,232516966424616274105480795376309789216759448471175912212813637553465072726356,291380788044465580995555669,297431321127621364546646359,769334106775140468987444722770992218267738424531136856,769334106775140468987444722754067256793133616085250393,769334106775140468987444722790335031381572491326435674,769334106775140468987444722775827921546196941229961564,6302385002701950721945147412685410227183637880879736336733,93912854945284638754664429771579895885872673763684,37189807122656219541861,769334107265794984951370656735355448310496240820203878,769334107622568765926059211015066687611472262669971815,3464772798604608487696331630917330688461027995740725171596825967112552,276876482852898336198144361,301058836402119036642308458,308303683645916501410689387,280504588657459513487667564,1238086333625758402057611096429,28383418785920230752371324843804618750015610052516299217438391385468088686,1904778989944496780155836234025114300643475628120293555195418886772479004433625455,10385831787681637027841506108289392,28383418739834451841131827292740401515405605160488668577548019261808357747,1350403942564537838235371602210602991923572,1339506933239945138193621799231560516809077,1677052415984955215267060047235450716205430,308311653486127635640922489,156867727846904408840717657774124085627,2387036148129485328607315800509,85080409377202842645930999019253576146,422945897874749479310956571752298086270146706367073709256199811539,2525666087502454565110855283157,232516966316715602161294772418103158884684529981574210882346307785094849278436,422945898291684058725356872457697021604089280231464298649293337062,3464772795389947734515356101935900247751065784187068980215667131068913,127827554245515482259189154364904590203648086748131000423102762803113159083119850071962111]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 42699048787504285485200422328147186481720251891376909568266673059966855037469418689433230125032613027446880293756097137536389228927270558048274418430873835752547281142849646514193621125338817443692640467414183314051027319910185669853150093834816768874921948331002862892779346110137389548149069960185776872063271447734430627091251650931202168588902984025936335903490287130292391838826126902472080363521461386344612687873957411290730652306120672909963951358339950933200848906076257748179911871859571312326947000477095279192353661298361067160481260995115660399544139734498504811010138736670203696899359207527689443004160979463358842330875113424525995122755193319251391286875622648073186429447671251370260251179002628533027267730381987656264512927218306905287036637832984514723302002197448650774060907250006772521231965438853781846628290567851367244458913407873493377366039796524389055608389307482736458500121037164352246889419539551566581492468868931199617846308461051292898967266067296472320106667592309287611613706019503013413319865886456772823381786493955217147216860727600836981771368874722796937292720784129666044313657903567296169214270542711425683718279642025453406407116755687764785424400303888788789344598443099618576662659883862812297996842552232595983289236124350112920374616107518421040969789225687811490675274432939897079809970127921774871978008308149169499110513797370816228018657580415033979089596709880130135987299985330232676291049869186591779831158199605096212713341060397223702321615184550081713221841675497825900797263503732624388529545936397153486226121507380441960675801415199726675592826833454659313512983772521813560029099227814988467861292642978819690537107555236460335996650471900484973952701509991143046448233210002618918367126526143908684055823958162461311475390131009348008508927475165338419261506760359550149058070159411731543894509671436730557793628484889130734903832546688015976669706156005992266598045818660827938971611446246775065860002755672335424884491764034105249990184412013911671757957336944655213548034847393727748756268222044065155847949392640367665093004756787898628467962818936678564873435013676030757620050045169762890153276452439864686841799932093114846158188524066769319927297807293633569687073393723626712740548420626666960309674632187722173374761868224591400820448690816857380921125720020757116850831744502479684680521135484961905823244006465017135218823672942042652649663664605168495529611391587693116809628659645599025673724373936679523762208035260765126023866069135640295859129524288116891920044642198301630928282158885403835178423102796721194656144027563252527162458158101611249136272518690339748055034238739926483856384171057265332869508307666971474652724406200071303215724055615261028859023359225618825714639263271160073779483930400894317126448692021032185375156614568946914659051182372390118768728245541845016595007582916922687011980742251541919402712754314476999643734726304549223959498723205518461271480682910878609135396868870579342641189214569264991317081144666062606716618340750700395446588446080204100458217870071923354018838274551104315954828212077761238915277751396945054144468564580419780532530035326115418948821591273310508254249078972295464034453631071778421376010783917902631512041740785836912517551157129617189651994879244406867835752775635439760219208959064863922751965188750179882347846663678757924790531821468316625306902820277931692369276677075003639632)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2545513033603576424112944853511,232516966316723829482551929182128967740896786293251746115131020277409865708055,51629137924163754798700751393078271266088869932088005992821366,422945897874749480408019414695318769881716718756212104326359724708,18600585601120942587113599606697196462533653165,36602375933722696135344,51629137942134380314174651592403303764482252891578339852989107,2525689066096335495486969787061,289508606512030323010768630278935520358377289896096669738421612232904396419769,304684728399037254392525498,6302385008913332604372917469121421926532202672027826303677,51629137954107001905617147958055815108041445544662264458425025,422945898021964843168833996468736491255346373757317782326857347780,769334106775140459681469310743880954837706325548249797,1904778989944415892088312534944115687839681591794802806331467863257877369775370956,10385831735697826784412456428417790,28383418739834451841131827292160478677121947971870758599767333334199448331,51629137924163754798684417839952784612276484676274924385219341,51629138010976953617371902113032000741855347850133865323475729,422945898487861450543580913925830586481296902234128437769434739475,6302385000508270849446787307833871910560673652013276082992,534840610267316127455163652395483589378547863182620950356504261425,51629137975059087817188346508236196193982345300172923284140850,28383418767814457288529559147625341354887170586932259988321940417136210740,6302385008913332604372917469121421926532202672027826303799,2525689059306906763283541832504,103778080222027099706305824702470146434687910163260,28383418772750970960505150991941767424435644729886346935159175509682598717,422945898487870430009506756181310898950766247151886343758490284863,93912854798281992198728645617236189587788096516928,422945898291711000778672982311442479475526671648687736118989206337,422945898291722975227409200199194965185483765385439063751326085955,32470161148235592414021,297423793991242603572081478,28383418759588542347327881009756168505969683126187087246800559018016158537,422945897874812338862690230851428222758542535877835841646298575691,15416493386689754228425211498804044,2297874244812247170029719925581,1548300533174973110091402979227324813398060958724908897707996878806525951185072056540552835924,81091670744159159619976816494625862488,51629137972065932865386173887336106345635883983008650803196910,6302385000508270849462073754363390155309159047453284938736,18600193673603823243459917213161703733929849842,28383418785920030277530433729868774117584391681802129433018498251930645503]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1798960125587394121892180048380182473574526543761239799737755305965264792774994522404661077646403693910344202176821792778802267826246810518312258902996839328439243020418946773165595795893792812544818911354889984695932654416135989696604458613284194891556700385272816454338325311474256116957622482003174227951468055606204556025195812919102446576381745601367084339312619275340356514756892827810969923248453023079550968675827638156668285536860223839178281575079574181978133273369138589488184036075307541696432789431900778643665021614891073237769513402656271072000681656772943388276856634492485049890211717174614827788077208905010909330148323867987452247578937900538162460222987109310318784791055185748551302027864061033079062948334613169620690021639516110750428266670274818498426192475248512179167865357496101942972767183321441909908066394587732480174783476428007696795309972553115103713657152743884353838534792098216631256894292304063614050613940430934786863215567359850219613822373583730548945567347664962736744043108181444075592225280984621577038222022699081976284422046641979028672607613162233593657602096012947635399824339162609139878278326587943551856668413714458196125032292593534273122859448502001201976280896983671908798313669412053516034728463237405547501668733427773212502684234676308929722285079492983474790343113695571189489584077587081726924605389227834146982385499236014893451452522820643221822529725466783277069261473649022485057552755470763536181849774448663339813408840501905517889246776175569036403065738289893620061142150010026692703711265697557944430770413192904529600220747606161726778154931255888684714955455736829892354020484880672892474398251419643612155807164624107104973630141397445402897519166140352945148264360228077652630051288001534170379953143576646817177458040336120331027264288607943584328013836455351343101674992012637838542180406985896291413525421288360966668757661977476246297738735397364416110304665187535550441097141356714511619771405506394101864911501938074895292590943100118429565897439803559306562354988228574865475571898808833013873614349913057143840582326702664224579196280202517934546753386101608597772114742201700701260941176969352593990711498380602144520009239172807513923219714018252512428923989389370735618621872657390156484735424611348278332276680199858342765171561968814451594205527948845891916078594818736279044200348153132283530682295068073565722047489861005684304661259458176103002712040326120762575365074059895666436874429701062707244372637738584947860772523030930347862870441714160616819375104918870018696718456381779088764633659937770102798971165053394003853892413526151890952903694932677935659607699241133768991620682946473502241557591675144338647826443056506211242190227177557465449814069329810887909058340236899041362221812512985965520868278022350574362738790892325161054332646835021636171490080475805021411480357039972224478314605313123887090734817733778524664430270828914808777036365821417465302457828466446138222546917558280844680482945299682182260)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2379065198257740642611324867953653184388709478764490116843913265043706316373931050,6302385006355704695481710679606458294145005369018536604906,15603949470241600398308710328184355414830415162048238854312723410730421557954960209143,6302385006355704695481710923292496073978329805656228279644,6302385011106298814884053724007848288527201202878909691348,696981371668389068341547059902327607145945,14318407021396939443587215975084964574723225050,6302385006355704695481710679606469176100695379167549502940,696981371668339543485387276937086462899698,51629137972065932865386173887336106302113226311299894380115443,1047163324440156549748194100039663029945283660119591941006743835063359728174606711645851792895]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 43088209879453433418154205275620475047410450688988255745297553614319121735431767001606240593059899840290039253425310288075618413919630603888463580914842001824325951742932476431767200437527368451511807585325762521404256509321573328842039914555835958166847087786301951143403037063174609554302546283091947822587520718066176300521176895300979521450693857760104092347000844978471178766472883919971600472300388412577474528151673486597658638369052030336376610732368097798144999017088252222597372817038745432413239017009621468915167261515224852902440482067369061443004433419595004433059868920524207485831208576228075907753544216278072713028457076638862750226916040294533315916730478507591660950142283198847452859872377037123884135692511409400507342895386465786911286394627023802296188458748053910734588591276280331396217407904249136361790413999749537720000040084491588346040621668388647709641453110655644278044432874396763855867784021655597099563062716160024077964806127885923593886398009780016126954141414619681498293986294932898488729998004337940718046799741712630820464440196690640969548489228009516014900746883413727442360867971664991603781719147768716548013808862368566894870188708881062814945906731194959349450739678280046415907023494836644745664140511992122720001769605981947665604451799389351654597519806921610710689850433423090020284717113713690674549726604626907873370611380569262135685274807151452703784648633790023153413233170658631161535109145667955840739616441388529308910580265658993826902733797009347697868878565512580334253418699727511647972132313744952591489776010303267874604780981961160569182933322759372720931326120238634150336415604150501626203252888235342509623813421031856682793600039042949943828098593623798791982244234403624971592890929468527775186897137062930559642488270392309098640629160989926863925916860219997041274012986243391682300416597012175596478714472424304772088199937478429436680812096693345197313259440656728610220621770675119474069628365029280232106833401303566669017335925516803178593623745236131308430585996136959130497121078490557626775395438406273420996757760700139215175779368571758916912546559464916415413524431290649091499409971588218929443017385908392701159158096259288604452937263761207351385585900823098285650543791957841112754123562249188784535065667774736183395087722079437499288802869996756246936655573446894000768198335019519688668612308169131193554952964838021443818298000077568540797063062608472171255423064816010350057753471570507515377014620396453261371735963841935824048663965019664815683288498960285445180793060053238952676314759510227411933178809488885988286160716221871995505838666561702950630113653384469917524881984098344023080043946751894615020524825255452212737370448060570589918656247612028098272252244356835078457296310668293945676134659689416)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [769334107221155358335169760694147740335952987599844898,3464772799408077509827288894833620482906928660383525257035056182900261,5621571825998783146667383334437602917055494257895764471363630823028284,232516966316723829482551935168805629536851455305742411314887318624999794718270,51629137951115673696953724595479284720197123010462105767687743,28383418739834451841140817720196274267128346623368023374294399364306089546,377257299137184002355193481426639610646680447202145348662974297653716865300056,2060180081139954184440602867294,769334107622568771908720977241790669243623494707492450,15603949490147562617937022671087004827133641754318716041274495781395026674290260883053,3464772801015015554084817311860996275476479735648227108935305140287175,1904778988066601611121065452902855717567589129448596330290944712834415607128307401,22828264262640383184914798470629250007303944810127349471925145681362454807909722142410,232516966316723829482551935168805629585887344903393106724525971031964699637451,11240621053782447811093171328805146005700261585,51629137924163754798678973319972669094560982675423303035697051,51629137924169967162055549947339473842936374640918492055779228,6302385005990730873793114081570969873964393557022062065565,6302385005990329378711772469329190999825580102890583668638,6302385005990909279754702326556102159710574743914109908895,6302385005259578467483535194973223912361388065116371466144,51629137963088295109968481300348888447877700487603175742683041,51629137924163754798782427801932506045365537164753120518911906,6302385005990329286148986491815789499506166183366327449507,6302385005990820076773908204063536016837484150468085987236,51629137963090487585606160195612724275634340068374486776199077,6302385005990641670812319959078403731091302963576038143910,6302385011105585016807145163768433995160046697098643421095,769334107800974733496965962374076415424810386755336104,51629137951113845794072781834422865603513187114862906576910249,51629137924169966983649588359094488710650628459731600007935914,6302385005990329286148986654075066328719529574944337737643,3464772796997793138873275817110354739745119109094309279899729013946284,3464772800613820604184806507432839059313554467236234681853276524033965,232516966505512575580454284241666171504829032396368274400249891479397889652654,769334107622568771908720977241790669243623494707492783,769334107622568771908720977241790669243623494707492784,3464772797801262166992370129324696108470503642915471715511433981507505,769334107800974733496965962374076415424810386755336114,769334107800974733496965962374076415424810386755336115,3464772797801262160995827974626686487457967895892877801690425939900340,51629137945129362990446346243003769475878867852126140102522805,6302385002336575192824388301335254566314719814659097933750,6302385000508270871242805234995836013780686769978740750263,8578361951823801628519936984707798014672426731775776791593170356946572979091126602126387670071224,6302385005624953876818919867293545439926356608884946155449,3464772799810008297067845365956484846940033635869104624047214096725946,51629137945128266864218348065328338881766690549686664122251195,3464772795390168440819312700309805907783874735572998613742569317644220,769334107622568771908720977241790669243623494707492797,769334107622568771908720977241790669243623494707492798,28383418762877943616586893839339410474945358071430467448108589418384635839,3464772797801335720786174042203884384959517712052492470127384417187776,3464772795389947734522299126868269841791200270355132936239999364282305,3464772795389947734520471937583950844361046605737111796793826907961282,51629137963088295110110044748704777240535598955047938069280707,51629137951113846373892156996219067283441862203720305732401092,28383418776042985196077907279542996853092127618156041128675934162954139589,51629137963088295109968481300592574485662846690525615108306886,3464772796997793138874372032541333711056264438861719582757916987275207,3464772796997670443437341623006089050538289674346084693331615895435208,15603949495577304436464478073013715292781929713289872169730466747212472336287691356111,232516966316723829482625578763847878774537346651898643465336960598808111921105,28383418785915007419074798963672268976664249294108871987555956136371730390,28383418739834451841140817720196274258486174150528875820158021943866341341,422945898021964846822097429839499674082967274445649485539841062896,3464772795390707903198229054800498763015156331969339477204676031461361,6302385000508270849448781474346102942796756145760791083003,127827554163997851436158992706108618321049663554087580265062018029650479636892574190319615]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 12573363575409028599261357473634163911647710062778535373476954573305958130704074816995292763742408551502020388776156840858833510979615298134212949657349722415792744759688444323500325454233232457356180566477837667731475199276601871352355761833667288898278944132573473818973090509482741981035521860942906135488339368173286987262853174914091105709252381047294413550519152066471827901484350882394863763278265637270925530125182041163502521414936847334353212706813345612901208185552725915958773378396326233650862454097146600636111080506309605750679102131473497188505752002742715230070533229421082280526332808569749131233417884215092488816658730802483642805975105994289009732072329396879473108879304548585453744069530857592692046206849623549334890343357554154730325065612306942440022793487687564605034104139024708740611067508398057822904727556490224297647115928139927302858417066183550336050657520870162519591861976420097230066131055240386290280572050756964805560127856509736645129912409201363906710776553842180592406458615411400930309770455663427875272668850946622830925855022680432389590257717344077462990701575107835435218254078480390285348129433223035141178314954124159529721063041054189312160752682563548431528515579594436119940433933341986392390985911027609878689466236472940649501774098788577688606208591383795450056596422459680366895453005911248618968058887260983930072514636393652300293827746721227736569571543989978899423025341485932999755794984939604308713591526443678823602598064281315674798088101741090390722750008777441050401330433381285608124303173694199610516270794317661917820455199796341496200348388950667805843501873595100945819332794653413343993914827015477794041314445107434571270267333138737861984194255696809801364207069447217392695423761802716753174217135193454301290291339064446111284337983835401413192404965577011299751427415412051542602147610092827585366933626936644812592713866912250500582683398057671391676688207519950233188120213037352461379906055807475396114328569366230276927097867752007325407026761081627757093392893796014171602351498550197230503817215771337507479568175573368606609767265478005899081014910270721376742669337051059838562847887545304725711461602601023491636101277716122015896221392194833322140616399299489074694924728073828144548476541613428044698504214014090439529624995206407436838960406934339749481734222029169836815591143662519090287453395841589158500225230295606294510181966998866659996335644707572200947539007016918726261670504773931095016084677881518282784847048679096436319508639695478701396497136008129740683410227543102375400091070700587069570435918018701987658341613214343955780840349489064340138679482039485370404720925293206655952116752190532723444098695934098854392358587671412198568678625542931488668804191955488493066171029208960260160748155785109271651308354705766421059661478146056472648018450452810005349394407189187982569165194700014763470392596314983408951624204706478770907946312992162288812185376914542855860809010900037758381169295818632531603300886865299327620340400058725481666804449527099948578200505199263105876)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [6179764405150813292115511479244305510247272094887771322704,769334106507357281426853207317639519384369646699198890,2371654504546552406104819588801577014568344636788160629832357829315342600747530671,422945897997444906840981048922390111829295518227058188178466716114,232516966478544401390517026443070217804813051057392839588371515544678899300842,159159039600613731310570363557776667844533480995603122052985104801022095276901674045585919]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 777007640379906274156716372237760318982848869387666703041516343383227922626121493046725313915478684514544191029113243277567848298883785208857640065954803521107924351391887594889809995190781134023739755915664877580514810085620249337574314589877282114158087795780884740294543168168580080309976899586904107386739772106676460324517320397353654174179662722606821893499276946973456279108318352661884213920045489166706853831587762798740523967668969083003938122931836517060533817506299286358984641496904111150595836251151433281316525545586024680659161193122657704978618494357903269531443572325622231586286965468232278006128465220523925594745953543106918627071125153735708469796776015304596220229466368238906311499660354911615006551808501801898348158253823405842957121053682910822055483511131813513335753364277558283330281767287316569774184584847424874832776905648374241261153392446778848062743734581921945256917642939541440912958738294005634237544621670968719817864416001250272976786260259246840178121315235341434138653758678432130781533048359798059628425943962185325538169999091752404930855913848349366828972923399958175125675724670402618200939319633979490907507391481197862476991594760126368467251548706651472367047475595391953641155457577794931595212123136876686600007573603855872142427600836100848461882147104780253493810448943390858502296503136366268959835979170296589815672774755872353075526875600118294846859638492457961044348376288215674030258828718145159358664314347995736464049783416462037127905254981386806731920903584907525581242267259705552847753165303930129005438578598922527088947081510572565316594107681429506929945378311123542287765300843637331754959526652999756062053924485108444836972958267737861924856946140868753871061593489410467099715949742947334287748343019986900421656812523303572353611272199365837780269744316857075667970704644644764894558109441744989013653410250602672750626107847816844998608398613438140627741545056438300583448247999320354535961345540506212076265660516616491794903823449353509359916254005322543264711863741066233123268515601084302765739109163945743465087574655603031496128174206486589047307026291201891696754905021549300270055338096801581883500866132138396628420582587882877990883360577428004324583403377608527448956764102310248894108785531379608748392459810643575555663869686266735073246771297366178238966601523797606401841987475847456933821253309561555863236608703155393249986831077694718195477062421434519708279736834108596248535366100636740852523691960250543187416188770527850312610526504102575167853372806294249444686177194269483277545034544708518793841366806930569934070133043919821590629753138932542130229803850794423632156959302036374225306626326684398378016722456825117967937007034789260645498630000550976896064453536676036621315677351462736)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6302385000508270865798285822500568179513673087790758148868,51629138007983797104430445336771888394407912807096490260347653,1904778990717384514749844388313789800521820558589171873654285100474165957390940935,232516966316723829482551935168805629536851455305742411314887318624999526284040,2416723743319369188481472019211,6302385003067326011489839760437096982672861324487064206094,3464772801015604128156769852725776569009750405315768653088731639495439,51629137924170697333027618979067303889180698148033933951810501,3464772795390462706906673144340480625823332684173399179369810211290054,127827554252946081269773191156137975480200212038999713355426510191349260726916197666175955,575684125701249832798404589826235561426274637414512590062555974419616462865624724246392786348413178264575]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 11198813741964399861022989622684015879070887179162261169924933719812333676170001279764984807476716090659102424673785916322751465955462979198373302081220509683048803768353597318120577463137489462412173955471154370291064453795906470237118684434796952196820230306026583405036136791008803402116859954947473216609271911323336990191069866572309495650239552766576842398892668863915223417038077844801893681399574222505514312180633459904825751235170635852338980288696761608379601792282044976699850049991154985945031841466109345454058939071664981729476926627826381911273824183039872850502307754272516189242042658619784993562031312477648194481888012061322767379166639655752423508683770587077492478347001514511347596827299789133938547555725170856987335386714934098694191734297138624160676964146993699665212868002095962767070066100628224948808016696312344350004752845885448442699897312146847829895484955359417792447852130235090808089779429242750957986725348869993340187274666128375297465102103060499096883811386843629379631827100582782073458699498992552047305886754619694928868692166692316196455657252114045961475436620421862120897194712997864909722551453031510379478064479607236920259669676316574719283787118586830557297532888094076125003665396464957106504878519978418017053655784303008034520369501472380155502549553929494522169967817633425710427514135623662427635083560693038795827043511327770208406967036029121715148562664042312095522499854016770612348379972735568358714989469296859107996226806953269991941683369803659368463408404166160643458036442484215306488679872728187104137627039768107765152517792664455696151824135119019832383119265735686615252585790842095226301501503491260357783492428600156422163280064129217772733357729159664047615018874767328462900790740506783011542706403131603523975847613372845776699734908256512784645605865727149080035651819176480298356054463265651642617288010122914699709822260378233240637757959928943066076222384586216295612337887898385994398485412034728870239304494667295235235946614108361796548544776046792196821234118370453129652027208663937602130795592201652465219093322507410756957804084564927678360094551232886946557159709597266971642620493849980233097355796810761253961200427447804332752794818389960173493638376395650856641983536048726424874849477623722928373355682468775511380728964979973929309004746932359918921208789465271513644665831266069954017129767887708707279239952636607732761611162259922825581823209754874047778315382505469658554226376644001100126550854877767125743099731269331471838793171044914704615777289187245697249628109538894587288320880051219552844852431112348692735170273307266768770132175431152428223156913252640682006596138746938589838276801857221384596131668477307134172415768362778059905767767702700802191652267345589680735449778474961670313278960666878925430032678819957138464783861224)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [769334106507357284087256310209421825552682703383346614,6302385000508270849446785198324567026578317177960413445560,769334106507357281426609521279854373181438408556199410,51629137996011175691415687299185278640023761698595131911749110,422945898463323551264077321263901100078558342799908736245829647871]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 56929653300834136306245604365347459147794100009772511340449479288191016783272572590019819326118943198418638218471988040567201609002596068960722942606583651363676504942546342602957109634248276742870466023030581001624763006415269960617624885237812300975712968135130450787742410480992847236607923473826563504993549016459091599564295623171869113596644701723240069727211193415777447652540878922960740554675737721417437703664045872295126645321890776508028580724178124458498717843511821308128553143324983573090939103919329945439751472889638614292361512775761732851152847785565198576733818801330015807812845049373913780444923966348910762830197852801475133610380058826981717333417431394121582356195801260830754402979927979960058047117634770287046169630324717200404278778822036994127146827632248177292592481970278070413231255165140485562050407937668534912013948793646093305577877901025351301825363748691982569624251276956080775205017008534395107153381604516951902133209389183659555531594267090258677319130910714025992329810053982829945878684050041238814331964780431841507485367873252416799606636956807380073050751271413075382030709498106956759192464818893456191558486502924946042250267757292429279426541820845861372620437358141108430290558241474986703826510757478221259591940092930801640364717292091842415372221854353547491088357548312909675084907723011602403500576072353577502795108590626857017482813928914075418603966075175743208609410757660384686435555397993440146282504834010224037284159880239652767655724123755975369044531155412710749588009950321837294884857213118885344766867616336754767982075844558214358310159231862727955792594360179685952871776491709686916579409540981190862362529358337754665681248798028658730950830583753476008357364850069904505139711682791011350818196703068386148401251479428604818489863523519799565203110635803225791489720044456048030073622219669567186674172754150124958120753852638008279360800632131336383901582585981152948139697276882027692788305093431067416545939778675219410867869025118110211081714155607763703439599356372232604942147043736856120868146028312969466371335953934054619489010054566670779176263695211322109514089126207918468794206269037174993741271764448315512428357491888985638294504342245884571681147705145787900483047365492861283502328059552283203780323892497793977603129767517692856861191372524761941700175934835741288447507108374497590910612231636764395363734909700097440789181768183512432399159205711487412302024206701481776380962330893890249500091638925657653910164424206511724799003594104796799873982383213932549454224500454742911280445474448224471044545997353966094498482063054064550278340776615994011291554404160644762437530158862810709630661505617151757285897677389184033263799682279229600032617425811026900455067350329946152591537228603231261922023941651789)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93912854798261386892896670078107223288749805714972]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 29 s23 15872 (Replay.Compact.unpack 29 15872 382290161753732956749020911483267908386017590423412492753884177620365388419796504556149596385674028369347494511035614226327487429145818347399179451804923389329188)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 289480223120250435232367464016191736447315505753578246863530980225857427079168 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 15900
  rw [show get s24 15900 = 289480223120250435232367464016191736447315505753578246863530980225857427079168 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have bit1 : assign z 128 = true := by
    have eq : assign z 128 = true ↔ Seen z 63 1 := cell (x:=63) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 127 = true := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (289480223120250435232367464016191736447315505753578246863530980225857427079168 : Nat).testBit i → i=29 ∨ i=40 ∨ i=53 ∨ i=65 ∨ i=112 ∨ i=126 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=255 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (289480223120250435232367464016191736447315505753578246863530980225857427079168 : Nat) < 2^k := lt_of_lt_of_le (show (289480223120250435232367464016191736447315505753578246863530980225857427079168 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (289480223120250435232367464016191736447315505753578246863530980225857427079168 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=53 ∨ i.val=65 ∨ i.val=112 ∨ i.val=126 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=255 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
