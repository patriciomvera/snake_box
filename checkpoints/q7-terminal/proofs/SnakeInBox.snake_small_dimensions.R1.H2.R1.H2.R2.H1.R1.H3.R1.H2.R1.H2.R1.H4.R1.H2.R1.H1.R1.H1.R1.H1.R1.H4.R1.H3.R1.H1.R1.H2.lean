import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 77524764762243) (leaf 108311895646339))) (.fork (leaf 1105927) (.fork (leaf 39034206347267) (leaf 39035280089091)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 1122313) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (leaf 7379454317793297612932) (.fork (leaf 41232558546947) (leaf 111610027925635))))) (.fork (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000834017453136196747268))) (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 112711552966797)))) (.fork (.fork (leaf 25840603766799) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072136) (leaf 114910844559501)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114910844559497) (.fork (leaf 6493974569610265067656) (leaf 7674638256168252850316))) (.fork (leaf 7674638256168252850312) (.fork (leaf 12645793161219) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131))))) (.fork (.fork (.fork (leaf 29139004465171) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 117108257235091) (leaf 117108525670547)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (.fork (leaf 117108525670533) (leaf 7822230218758660702340))) (.fork (leaf 1237015) (.fork (leaf 17044108140563) (leaf 30238247673875)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 47832447000599))) (.fork (leaf 30238650327059) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 118208171548823) (leaf 118208171532435))) (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 18143619768329) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 87421711769747)) (.fork (leaf 120407194837147) (.fork (leaf 120407194820755) (leaf 8043618172539877081226)))) (.fork (.fork (leaf 1286173) (.fork (leaf 103914654638229) (leaf 121508719730837))) (.fork (leaf 121508719730829) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))))) (.fork (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 1302559) (leaf 86440483642843358226989070))) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 18144022437905)))))) (.fork (.fork (.fork (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 123705863954585))) (.fork (leaf 123705863954577) (.fork (leaf 123705863938201) (leaf 123705863938193))))) (.fork (.fork (.fork (leaf 123705863905425) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (leaf 87650737709102135901454371) (.fork (leaf 1351717) (leaf 29139809902627)))) (.fork (.fork (leaf 55528088969251) (.fork (leaf 55528894275619) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125905692565667) (.fork (leaf 125905692565637) (leaf 8412526037914533249156))) (.fork (leaf 1368103) (.fork (leaf 25841275035683) (leaf 30239321546787)))) (.fork (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971))) (.fork (leaf 56628540203047) (.fork (leaf 1384489) (leaf 26940786663461))))) (.fork (.fork (.fork (leaf 57727649128487) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 1400875) (.fork (leaf 130304812884109) (leaf 8707709976289488486564))) (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709974640019669132) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 1450033))) (.fork (leaf 35737416622121) (.fork (leaf 26941189333009) (leaf 35737416622097)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 35737416572945) (leaf 62126769446953))) (.fork (leaf 62126769446929) (.fork (leaf 132503030833321) (leaf 132503030833297))))) (.fork (.fork (.fork (leaf 8855301943827497287824) (.fork (leaf 63225610018867) (leaf 63225475784739))) (.fork (leaf 63225475784723) (.fork (leaf 63225610002467) (leaf 63225610002451)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 93694038668630720082395158)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 31339772813353) (leaf 31339772813337))) (.fork (leaf 66524279136309) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 31339772715033) (leaf 66524279136297))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 35737953443865))) (.fork (leaf 66524816023593) (.fork (leaf 136901614182553) (leaf 7084382990303170461848)))))) (.fork (.fork (.fork (.fork (leaf 9150449853405433594024) (.fork (leaf 1548349) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 68723839311901) (leaf 68723570810909)))) (.fork (.fork (leaf 139100905906333) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638307647519))) (.fork (leaf 69823216672815) (.fork (leaf 69823216672799) (leaf 7084410014100092207262)))) (.fork (.fork (leaf 9371810785588751548590) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (leaf 96718788228421268288241696) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (.fork (leaf 125908377215173) (leaf 125908377247941))) (.fork (leaf 125908377182341) (.fork (leaf 8412634141899923931268) (leaf 70)))) (.fork (.fork (leaf 198) (.fork (leaf 4899528711) (leaf 5839118407))) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))))) (.fork (.fork (.fork (leaf 14430052551) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 57730333745223)))) (.fork (.fork (leaf 48933166964745) (.fork (leaf 114912455614661) (leaf 74))) (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 70730204155725631133859978)))))) (.fork (.fork (.fork (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 59928551710789))) (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 8707854109071898083468)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (leaf 53331750395977) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 132506252353741))) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132506252353681)))) (.fork (.fork (leaf 8855378520966094717072) (.fork (leaf 133605092925651) (leaf 133605361361107))) (.fork (leaf 133604958691475) (.fork (leaf 133605361344659) (leaf 1744981)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 51133264076869) (.fork (leaf 51132995510293) (leaf 9003002018649834406084))) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 48934106488855))) (.fork (leaf 52232641372183) (.fork (leaf 103367511432038939215151126) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 122609976533143) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431)))) (.fork (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526963769417) (leaf 66526963769369)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 52233044189259))) (.fork (leaf 122610379350219) (.fork (leaf 122610245066955) (leaf 120410684874907)))) (.fork (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725987057755))) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 53332555767885)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 68725718556701)))) (.fork (.fork (leaf 68725718491165) (.fork (leaf 105180088500219139439820828) (leaf 123709890978005))) (.fork (leaf 139103322218715) (.fork (leaf 123709890977949) (leaf 139103053766813))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 139103053652125)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701855))) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 123710025195735)))))) (.fork (.fork (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (leaf 53332690051153) (.fork (leaf 53332690051105) (leaf 53332555800657))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (leaf 123710025179345) (.fork (leaf 9445746397716005191888) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (leaf 9445746396616225063072) (.fork (leaf 63228697403427) (leaf 133606166798563)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606032564387) (leaf 133606435250403)) (.fork (leaf 1876069) (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 57731273252903))))) (.fork (.fork (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 9076870068535266394278))) (.fork (leaf 57731273498665) (.fork (leaf 62129454243881) (leaf 66527500754985)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (leaf 57731139051561) (.fork (leaf 66528037642313) (leaf 66528037642281)))))) (.fork (.fork (.fork (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136904835670185) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (leaf 131407411765419) (.fork (leaf 9224444023324234498218) (leaf 1941613)))) (.fork (.fork (leaf 68727060930667) (.fork (leaf 68726792478821) (leaf 68727060930661))) (.fork (leaf 68727060930637) (.fork (leaf 68726792429645) (leaf 139104396091627)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (leaf 139104127393965) (.fork (leaf 1957999) (leaf 69826572574827))))) (.fork (.fork (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 140203907735783))) (.fork (leaf 140203773485287) (.fork (leaf 1974385) (leaf 62129856946281)))))) (.fork (.fork (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 70926084202545))) (.fork (leaf 62129722695729) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507057856721))))) (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288))) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896947)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (leaf 16443662515) (.fork (leaf 16577880291) (leaf 16577880275))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 2007157))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (leaf 68727329415221) (.fork (leaf 64329148571701) (leaf 64329148440629)))))) (.fork (.fork (.fork (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 134706483732693)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775))))) (.fork (.fork (.fork (leaf 69826975260759) (.fork (leaf 69826975260727) (leaf 65428660215863))) (.fork (leaf 65428660084791) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 140204310421735) (leaf 140204310421719))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))) (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))))) (.fork (.fork (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467))) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857195)))) (.fork (.fork (leaf 140204578857179) (.fork (leaf 2072701) (leaf 68727732019293))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196))) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700)))) (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302))) (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 70927023841401)))) (.fork (.fork (leaf 70927023841345) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590849)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (.fork (leaf 70926620958785) (leaf 70926084087873)))) (.fork (.fork (leaf 116061638510497148659695712) (.fork (leaf 3162371) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))))) (.fork (.fork (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3326211))) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))) (.fork (.fork (leaf 3482023) (.fork (leaf 3514795) (leaf 3547567))) (.fork (leaf 3178765) (.fork (leaf 3457297) (leaf 3178773)))))) (.fork (.fork (.fork (.fork (leaf 3277077) (.fork (leaf 3211543) (leaf 3277079))) (.fork (leaf 3326231) (.fork (leaf 3424537) (leaf 3490073)))) (.fork (.fork (leaf 3359007) (.fork (leaf 3391779) (leaf 3408169))) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3359023))))) (.fork (.fork (.fork (leaf 3408175) (.fork (leaf 3440943) (leaf 3375413))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (leaf 3506485) (.fork (leaf 3359031) (leaf 3408183))) (.fork (leaf 3424567) (.fork (leaf 3522871) (leaf 3350935)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))) (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3260743))) (.fork (leaf 3293511) (.fork (leaf 3162443) (leaf 3195211))))) (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3244369))) (.fork (leaf 3539287) (.fork (leaf 3178845) (leaf 3318163)))) (.fork (.fork (leaf 3490145) (.fork (leaf 3514795) (leaf 3391845))) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3211631)))))) (.fork (.fork (.fork (.fork (leaf 3285391) (.fork (leaf 3309935) (leaf 3342703))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3219847) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3408255) (.fork (leaf 3441023) (leaf 3539327))) (.fork (leaf 3309953) (.fork (leaf 67) (leaf 195)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9664782352) (.fork (leaf 10201653272) (leaf 11677319175))) (.fork (leaf 11678048302) (.fork (leaf 12214255623) (leaf 12214919222)))) (.fork (.fork (leaf 12482723847) (.fork (leaf 12483354682) (leaf 1105999))) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502)))) (.fork (.fork (leaf 11677319179) (.fork (leaf 12482723851) (leaf 12483387450))) (.fork (leaf 647179) (.fork (leaf 15033524320) (leaf 15301959780)))))) (.fork (.fork (.fork (.fork (leaf 16107266160) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (leaf 95667175669776) (.fork (leaf 100065222246416) (leaf 102264245534736)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (leaf 95667712540696) (.fork (leaf 100065759117336) (leaf 102264782405656))))) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 125354526933016) (leaf 131951596797976))) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))) (.fork (.fork (leaf 95668115193886) (.fork (leaf 100066161770526) (leaf 102265185058846))) (.fork (leaf 125354929586206) (.fork (leaf 138549069316126) (leaf 139648580960286)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102266124582956) (.fork (leaf 100067235512366) (leaf 102266258800686))) (.fork (leaf 11677589550) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966))) (.fork (leaf 131953610063926) (.fork (leaf 136351656640566) (leaf 138550679928886)))) (.fork (.fork (leaf 139650191573046) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (leaf 116560715481146) (.fork (leaf 123157785346106) (leaf 125356808634426)))))) (.fork (.fork (.fork (.fork (leaf 131953878499386) (.fork (leaf 136351925076026) (leaf 138550948364346))) (.fork (leaf 139650460008506) (.fork (leaf 15033172047) (leaf 16107044943)))) (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 138554572243056))) (.fork (leaf 139654083887216) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩,⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [5, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 7 1 [3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 1, 41] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 14] (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 0 [8, 14, 26] (by decide)),⟨(m.upC 10 0 [14, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 3] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.upC 13 1 [15, 9, 29] (by decide)),(m.upC 13 1 [9, 29, 45] (by decide))⟩⟩,⟨(m.upC 13 1 [5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩⟩,⟨(m.sepC 18 (by decide)),⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩,⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 19 0 [18, 23, 51] (by decide)),⟨(m.upC 19 0 [17, 23, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 0 [26, 16, 56] (by decide)),(m.upC 24 0 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)),⟨(m.upC 27 0 [26, 25, 19] (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [26, 25, 59] (by decide)),⟨(m.upC 27 0 [26, 31, 19] (by decide)),(m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)),⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [25, 31, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [31, 19, 59] (by decide)),⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 27 1 [26, 25, 31, 19, 59] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 26, 14] (by decide)),⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [26, 22, 62] (by decide)),⟨(m.upC 30 0 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [38, 42] (by decide))⟩⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨(m.upC 39 0 [37, 35, 47] (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 0 [46, 34, 10] (by decide)),⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 35, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩,⟨(m.sepC 49 (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 19] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 59, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)),⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 50, 62] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩,⟨(m.upC 55 1 [54, 51, 39] (by decide)),⟨(m.upC 55 1 [54, 51, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 42, 26] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.conC 9 (by decide)),⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 5 0 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 9 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 9 3 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 3 (by decide))⟩⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 16 1 (by decide)),(m.bitC 19 1 (by decide))⟩⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 2 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨(m.bitC 42 5 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 3 (by decide)),⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 1 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨(m.bitC 63 4 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩⟩,⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 26 0 (by decide)),(m.pairC 2 1 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩,⟨(m.pairC 4 0 38 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 26 0 (by decide)),(m.pairC 7 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 26 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩,⟨(m.pairC 22 0 38 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩,⟨(m.pairC 26 0 55 0 (by decide)),⟨(m.pairC 26 0 59 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 47 0 (by decide)),(m.pairC 28 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 55 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩,⟨(m.pairC 28 0 62 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,39464439813,43759407110,28589718409226,46182978195467,81367350284300,81369497767949,151738241945614,310099059052559,433247582588944,50583172648979,59379265671188,59379802542101,464035519238166,85771840229399,94567933251608,19596021785,23356477466,23354118171,27649085468,57720213534,62015639583,57718050848,62013018145,195732665831460,459649822396453,204530908565546,178141553659947,239714206650412,239718501879853,459650896138286,21745864752,25503961138,29798928436,195736424386613,490439906529335,490439904563256,208932176760889,490441517404218,490440980271163,481642737930300,230925091967037,244119231500350,244120844341312,525629646016577,31947657282,31408623684,33021464645,31947067462,31945494599,33020809288,33020285001,33019236426,26576785483,66311589964,67385331789,65774129230,65773604943,65772556368,66311000145,66310475858,60941766739,60940718164,274910391472213,266113223659607,266113222611032,274909317206105,274909316681818,274909315633243,257312834621532,257308539654237,556419732115550,547622564827231,547622564302944,556418657849441,556418657325154,538822176313443,279308438048868,266113761120357,266113760596070,266113759547495,279307900653672,279307900129385,279307899080810,261711418069099,261707123101804,560817778692205,547623101763694,547623101239407,560817241297008,560817240772721,279309511921778,274910928015475,274910927491188,279308974526581,279308974002294,560818852565111,556420268658808,556420268134521,560818315169914,560818314645627,30507002302834934255472677865918590,25962752060549764190518612958613632,374793864665728548109258884,25962752079892577304352679485509766,27451673835331179581577,6174249101,10469216398,36780085392,38390698130,120960507809949,116561923903646,116561923379359,120959970414752,120959969890465,33650536567599693697186,472847183614117,481643276636326,222127925072041,508035851194538,503637265715371,516832481087660,25962752060549764190503219527389358,101210296496,111947714739,86177910965,110876397750,696975387951878086046353748768247048573112,3733767402735228284338795843769,28558900489821163078034899138744506,461828554846805744978694332,494455678061052546466844862,295012731600610359648587968,113021456577,116243075266,295010370147117758516138187,3060342529211794655077981491404,116242747597,30830500685095895032031022117589199,113023684816,110874038481,308311653576219430940381396,301057360662582140735721686,3773395991840173693419877044440,696981374102783336584288512231770890440921,113021522138,478750269027835068952154332,484784271504135513069195486,3070237586602510439716137668831,696981373615926277934134157719443315626208,2535609512110016986025940717796,37783417958417406103782,3783299521305122794240196153575,24501764877506079494713451443851502,470287788290532664729211120,470277161668759962972721397,67797605706495997883648211980384342265,3070244840157428127491185905914,1992894264339822927009259099388007521128702,24015571433298488652639064568369407,309521760077484981921517824,461828407236833154376339713,309522645611327497235796229,309522645665370692764242182,2535609513290716715134036709642,111950074123,102284038414,3783299521305122734857978089743,82956292368,83493556497,2535592586705838537843216519444,114094805269,696981374102783336584288512231770889916695,3763492480381408740881655828762,37192960000856571285789,37488324078818037895458,24501695552863879513411458949484839,29856974740725743986936144111046953,25151356598886822673028006196384044,57159562523592106204728568221783953712,86177976625,3080073407070967122474071757106,24989077542822864908519858592583987,70456386216624323759461067773664432439,30506011840789780536712606355067192,372358007887384040822149434,43204940494870398008804077117526118716,115170382141,3050356800613450062417428123968,479948568225676996370370882,101210689861,479958604479581744309408071,70457359891139638563532955323616923978,110873776459,696975387951878086046353748768250269405516,115168022861,571733533401487125740041675792066562625874,3733781910583005487027845075283,1938453072505124126963317885607733932200276,696982703574227489305465605738508566008149,22717170333583424789525594194350422,25151445798269497118827035401425240,114097164633,696978715322273227601225813210044405649754,3723878398533908723922275438942,25151356598886822673028008880935263,3763492480676610742045980365152,3783299521305122741453168021862,2773092081588683954088936247658,25962752021863695313052498836361580,25962752060549764298616000473764206,102821302639,162184964378319173067663356096038965628,113021063549,3763492480381408776077034000766,374776154674522877107835264,3070166259093691429063660081537,3723878398533818651929728487812,114094018949,4080405121582948001594859852166,113020539271,110873252232,461828554846790343225610634,24015403004543193405155310282772875,3723878399419406482655862362508,372366714822651027402133901,3080149569840360739476367479182,163514598081719703039442609691827179921,3050424501049698372594478256533,111949287830,374784271350003903954096536,2347400303698572666690706477466,301057360662648111433388443,489630011036498777707057565,3723878399124258614864468775328,3783299521305122770042350178721,32470161148251430588835,454574999821002989960434087,3783299521304906568672933286312,10304662526724178028491843487175081,114096771498,307094608108371947339878827,33649779844097590301101,220050178208687569570337198,253897639110315117751303219398483710384,459410703171527897864081842,25962752021863695313052498836492723,85080896402675740690495679971961868725,30506011840789780536690616122511798,374785156793719442012574136,3783299521305122770040470344121,2466254643221887598878313484730,2515763782460643935792207303100,2377097571032919202356698878397,301058983453621070770016702,308312538371308845818253759,278084522940507657128972736,2466258271770738349567987487169,170161387157173928150219493876086673858,1393962083348219515827364133398170193170883,170161387157173929478132861205995131332,2466254643222374060205836931526,3763492480381408751883483222472,32174472690159508328905,29517817271173190390218,31583672463447323906507,442485446296811935570006476,442483380261475680100225485,336094069753274360757031374,336094070185619924984598991,324003336069812544786797008,406215605402765844656951761,454574999821002981101965778,2773092083064675681564833223123,67796956609947007405797159546214552020,493257378863210619048628693,4278463442890525758129441542614,4129886453165805148516367045080,113023029721,475112864947218479671546331,475123491568991181428036061,484794307758040261008232927,109799248352,282920816586834130061038050,282920816586834126302941667,282920816586834134356005348,282920816586834136503488998,34536232493510022730215,2317694585100622562435784315368,2377127796244516961926984307177,27451890034504525222380,27451890003718199644655,19797969280834683930549271726264817,307094610216060972338844147,3070237586602510439716138193396,285340734711818994744168949,302264663006639271734514168,2525695107773648276458404778489,37487134910811498942970,26043881732822558899625518589284859,252573927969500865359264574892102455804,155537688445777277236388497035341140478,3733773447659474267062068777471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 700966209355068566762359002351118705972757685819459044748593134530363851802879957966184033523470849674392992953650856654222396603550511411335070520358889762381800104569011271974210866181441579018995758677651341332132206219434110493141635640275562711542593614344711689969382331098354213173835907225171235325517323986505084217077644116144485666081991857027492990820588655475304810971626202756297122785157093593115913560703049259922187996610621546954765126361168991651035482509816624778539146108803696559635791371256148861501409239049623949758700713469462259895621546270414853236013929163465791424910764294200604785549810950870887800861982488811926299817068812199482549227172018190135262297165593051486421160894704836629597539446785782892642526717381987792067496857631237068255392236971731134496690604291351071526221660982619470931723694997588864969785681841577064351534603777954024837472597020876793655884177378467945063238433781320783841932527940212725944107354414951135551880615600228733306611171056236242548775373877934425105984919612887678836368442708738648142042047571312404796819111130253940759079630387099168806512198096800673113759521136550533493442646809666782657486090534322491290820038654571306244432255987671597696085135211063041917544009715423790667401378094563409816889531085789187928277119823522763758266332186019265804417890200907151398087300802587186460154776853550188570223053830477015074577844566701194254757205006375154140728433394325485373977986189954307998661799667343320841843640629294515710050498426715744382793039118482940837455920933356064663725584540541386440046201073869730443485288255155945455889940124954490611283087631874594096949867830662067414511813156601887361666371102534335206943090279407182712578159566741536385126090846294461496454768279850693111494766078634065224764873345803476393514855841415724293153305858701570766610980281495840127062233872027448475772972773594045561831933197614793458379443152944281816556287179810090289827659072494656255882024084149983736463622552987073002191446560396034288467882693815184313008134447138817152855899296973523947689461553365134276610030822023271980944305581322120404352626319987573190958443177310902903388369659817702006008472102701330246533338933853129296338092607882098625405995276365153835901899879262468759967405478744133804674518604387935671235842775393477149966364568555994256219971448611126875497024749712127477490312345283848020227037191240798044149379410719851546823128499895946826470561661657537410223170912803353751509083292975589471538131936598043093083274785629283049601876531922749651625184415414091074935167187847820052086270219027500834902729756207721708413504395161768130564708943927334416147929540100845718167209602530135719234833719002463185755668651266890085770482349496330680432103268320444841056489574205490279159139911649799668072542034234060529534501825643803074509573700016309226276693929756494674940617405335510002715447460299057396395303382938110142605136202304855076417951957269673953682950640016913642393841734321636669938737791871078919385014439831516021133352745807704957582591770084715612038937229573213593054255134256819592010155067943893787964283874213704071477102397753339046394015179173515504994023300522818378032714889030159517520283199613328519084463968945186045458830435939772026824203307760083787873899641306714922143872080728592797017911983972803764902186223814482673964030157285318384555228837493989005515553661457253001806631929878412785631840918384351734768268428501804699902767707219815408021456100399164768230141223887021009250186918509511092347172633550354196023005841319060440745547372741038758952911503944338401718970022469864877400755890734936624041116533063960231161227915033950702614819032263690826296901830133573481434642967127338817242232600095246563968869061455468584716377291146297706366881068865219644941016528545304193114695458135794155381240570593557052752138098173713371653407573637104057647328043281977133760017220719259480510333617397458643861404549693008932631365502252528518322638405830547167686326880824320730883461302112798800999001853196654028516399327833119029483248855152100602711253705763467239492896098489762362432372249650529467961879587196919471181308317834958813201848613821383948030082608529410)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2129510768264001333967905722882,2466254644403037738517286162948,270826835087190140470202886,696981374102783355927101626065837685740040,277154422952952319775224271699651990028,102285611569,25151356591633120091309052928168499,2535573241531253212169137590836,24015403004543045831202720606360117,2228558059927122110506181628473,29856974723800044570495395517993530,4159633292952730481638818845243,2387020430027524740010880668220,37783490024808610927167,304674986644565520563868227,26043881727984345999176293940335177,19148892559436573398894741836927562,317309547632615659758158690172641915485339541842367055,3050424501049698372588841570897,2832520458062155433599218324051,4040787420632753455921579233883,309522645611320897482625634,2337497992753065312660327666276,2307797108824817486477393728102,4107742508908417639,2535609509748491449034037269097,309522645611320900167078506,2535592584787124932802786136683,32911838036754411623021,2337507670653596706381431476847,275662537807290264305570416,36455018197933184127626,224885882604043194320360075,34831632655242214118029,25962752096817538851017280992875154,297428959638095568348844699,309518217906306051203830432,309522645683378491520422568,1747811206639388179090441706963499981148869,3783299521305176813237878624966,1747775316915128980677936634074284507206385,272040040677724198036312818,286549217611358090137768692,25680714168521618854646,222464932290268044062331640,2535609509748473419229479867129,1285060426603059688532028966447478678033150,22393018254912194379214331423363840,3783299521305176784648696468225,276876482852898333780480773,309518217906306064357266183,461828554846816746537980681,1393965405119936693077053824904035022213900,454574999820996384031806224,4050661917871631396599383659284,3050424501049698372587767829269,18243686561005654557808087485114705637470835482,24989077562165678022353925388407579,2466267943767591076960090788637,658861770069454310715328574237959507874593,4129890079943263992403891163938,3070240004454149668973682397991,1393966071681293525720833334998239012524847,25962752096817538851015077942563633,374183153098463745821511475211967241250153042697917237,454574557099165003281634105,3050435381382074904257051628346,3050435381382074908655903445819,291376655703572692219433790,3070233959825051595825124315969,3763492480381156539303864472386,25151356602513600131871896405054275,3050387024349290319090063020869,3070244839271966386558696985417,28558890586300848794977315641627466,20771653705702918777550617446257493,2466271568626570575564973413206,302264220284781517201019735,27452033929766116103007,3070166259093691409269766525793,24014927624686742370886763183379304,2505882025615091113713096004458,3070196483124643542324197757804,696978712887878944851374525505055321363309,3723878398533602450560311923568,277153205839998114361271109541877126002,2535602256193681843239114412917,2317695794468839742691843314553,36601078573765005841275,25962752021863400093087526690984830,25962752021863400093087526422352767,444903593119979562163770241,555392667169343382335576779598782557098883,30698553024673011176325,462827223952971180708198270184322293863302,3060255481682175350000681489287,23319422840687685047177,19960278086147424687370381167498122,291384330359841057743475595,309522350535453506997752716,272040041236183747312161677,309522645521233511772427150,372367600176287969400624015,20771653702080126121739595567403924,454574999820965605759783829,155537931874327154052499199695538426774,3050424504739029172934121657240,10385792185696870026159227760055193,33832327020622881016240913838642074,10142403264408420234480365308220315,10385831800987052239343518724789148,15091123008167146522075523541242781,9087618921352024811390322480583582,30506011840789042396628126946464671,10385792185695836269885367168308129,85080409565416877166995646704291877794,115652977957319088488649421132820255651,80427868191265308566993721445680714661,85080734004719403193737504735049454502,253907698650631607918955630976775787431,85080896343200216404954926920842089384,11107110617132178985172921917501162942684271529,85080733846238899944036504130804290482,1241490983080968519200789682732888321463219,85077488393296385530404268844738581429,1677068371670753600593998911891938563756988,309522350283243140362933181,2535602256193645803446979040190,2535607095586705494857716995007,26861594155955160847297,36601619005720289907651,37488324114002409984968,696982698705854903083654755735878830330825,3070244840157428127491186430922,2535592584787124932802786137035,10304702164991035156725125017768908,290169648056909019190170576,224885882910287967639081938,17201266186720526109506817352963027,2525695107773648283055474545620,2505855422014891020492617421781,2505855422014873001692840203222,309522645611292308568740823,3060341318957683344359503991768,2535609513880958484486842880985,305892916078840100493890523,165508034357877941549655576294008361948,468285033373239776586210792628156408992734,631635859755516942799583328910709858898911,25962752096817538851017276697383904,37488252021223999968231,25680461966938727551977,290169058301530614695236587,696978715159895057752028337801561438983148,2258198499187486286597552509933,37486918810581583500272,275666374063410497268650993,275668145167014355499389938,35420883269812655264756,2505873560772594045336382411765,309522645665377289028506614,2535609513290770771524779250679,2535592584787088904016773518328,170161387157173929478655283160816620538,85080896402679367467954523859485955067,152375417452242818844555668332903751760536174892031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5973118311210512945208102962957193552351281268669473205704743594001394366644267389104518195298879101300791417915396162937913045687380207710768743336061310812838512946187097067672175419083029070973552207208455836502012387402154987296428945652938771307879633171913785711033710805265772105044475403279562920467691453622625275611549298538763962715370108153054593316856443699272962073863368521358705367975157047135744671343992753915011228794458772687108243478502404393338155542164557108390873471851145197417020976041637330289984048303933456181398691334928345991043934382901898071279281672500521221941941724057262144132164623315440129964489240518659495607003998854243635121613272833129119273787680927756712735290007389935292908072867216978471511348531388686239766190473456294163313193645004449833559900573834670714841578639388053039826794689254969909496325396962882382259546995487370322614732761131551992131229856581810514038269033110277039148410014014305141940115643574293008480230467902277039406241739725552195043478283708128727502232666469432595258188140374389805915145802251696627244540219664376391475450498282837858187618333967432647371411509021560961906091823859352403963312468730021281864260301897167206728543873401285694311128726862979302264900190191795705289673918895279339837478540534686853828216239098998038713302133296038214138764372074437398977695853914824303979568753901603106622663798512008733468101024683824723607849915635057285448218784956697724762030627721843361259602515124340245320213576130677018374096743837337967415889064665881518156997996338895438352116649936464374497819285430792261748352878073622900926079817368523951020659875354778652888597683878159146889296679829844730342111144475923865546170499399041709990127047454048437223709515038340487548356950866413111053532512069885718193134057580461680212024941649523572649842549672148416282269603365639488332506977930418834852703799417679213293638034194486468090036600442406162572746671585227262872203067274231505549833548040928064642081663790775412443027783615601437169234649160879264612673301690558186601192186115521883656927774883588421137461131448081093919102132487548490748663420632702109936574301048388273014820124929462530211527446607303497305366463033188434130220238570706455713506871570031290054177118360702276588664109097175286325826228206526413128841110589411992454493402203568201733914003224628095437375409963468787422428583885572028590309230143851697393431172563316468660769166767444745852549434759239407349655925650613813492417282909853899409706361809476692002205911465001209485942697059385903459921356968239007294852207347143215793049825724511187148910287194598120235015441447105423750101320055064503253926042243279649178337874945515656392006182918544789138606653651437692492508997199601890067883586265283631040694414266763356783521916443977846273029013188879957411044143686417791674929087368539199064438215268285459629965985484417123132797640763149683890195891894426826348729139382624948920302709672895871987564168883164163568332210797612028906856395344431347616525302805830403849187806228764812541421495989165467398896785573156564014391470434813497988909816416862201712918276888381839755809645375860672787064180394636469283708627408897677296500461389302723003813631294018383518764881749877532483388688600699277764890502173021562796316582137597044512821979631902280479654152356486118719902695495268447639118787830148468258396348752414591414913224829135527948031040834305016571616151889042186474075981335831416066384816772362017101739148141141619800276736869621967082695952265381320018687604367925069248556486268007582164802940217157730584634676019743298947029)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [46773717464511158394721261399979636542615818277892,85078462147038648756967722251363062791,25962752060549764262578407898846216,3050356800613450073410128483337,3050356800613450073411470660618,3050424501049698372592063321100,1693330138695022187753662765638481763603479,170161873994436420517592073447528207385,3842681952546502449131768648730,309521760167611957567558684,1393966071681323238697856449529861021439008,3723878398533368230394339824673,66504034169972064027454395122262738539460646868002,309522350427345129734837284,20771693319784471363913354871378992,170161387127459741757824890720892032078,291384329783294536016401522,51426725799382630886816135953678583561634759991297497770529907,31073919280669985137337926851466358,2693850619857224027070871639162,2505855422015125207673240851580,38873142909164873470536140404527803078843380684425975493039694753336267905,3050406367162404153156858844299,256319723558434733344593038,275661946304400851691803791,3723878398533872686337485444241,1916655063575693999298098441904903649039507,2466258271770233832047896237204,45749042318667342386326,165508034338052766886221319868325368984,24015403058946036005546125238113434,2466271568626570575566047319196,3050356800613450073412544402589,295010370147117773816501407,473917517606792294112367776,2535592586705838537842411213986,11419337386788614432134643748259989104413709490,26043881727983903277318524911260892,3723878398533530359980925162742,1012737487657125352147420550456086597145847,155538175223607764286074792613406119161,1012748121562419363268428543039043153302778,1012748120913322817904285194785550344787195,3852694271018453515847153620220,4040861164074389980213006898430,3922018920302993473822690972927,3852694278103012178428340016384,3892308359360144347225111991553,4050764677304114359831013496066,4561024039164517858134198911539033344412410679037368931588,14318091182861025958765528178576317357127570693,33102734679070388049969614834963718,1012750780342929491594304355894836433392903,33183864288462657484598990573081864,18243686607529851760905531464284864537988109578,8296536075623461262962002968757328209852437771,4561080912769983706220264211445280006282731109865821967628,123627291226918528204865446931775034637,1012750781316604006905566364672278699119886,8296432606520804679606613917815755975845778703,388084079742191779422967056,30507002271410832065039536137475345,696978715322273227601225777172449145656594,224887062078755809370215699,51428221664691937678772186283810940113639791603623763606017300,2763307036447318873935924303125,32210308575502828848766356556027159,162184315222353895374032518914072778009,2535609509748563508813944886555,2535592584787124941610959246620,3070215825937757376390993777950,75109576449606548619117637523169547556,302264663042668083249222957,6277676489182450059425797845907958892712411035327108781358,61871675757945497278984087039994644786441218848086118652581167,112906711155224912099422375519158583611733046334770,36601619005720290301236,421298987639090107238970458420337017405827188998108548573825373493,170161873984518391912179403048466847033,631603954388920033909855359428586725709114,93547211899800236180552425447189339572778282325309,1012736156238391615325003055817730686063935,2507485687931008125617464902405945500232577945748470600028979095344453,8296454395893565349007854901357721188820981092,1897365582245654233649588068811561252979841942990943367208244668096638622247458177,28272788618439085320557222167192284964408852219786320291486765845928875417,34236099683061311997480150287628265111771339329362219899391012500164351389,4561227585421979493441112587833323564381723033492156847533,4561089899178354579780475227768990137110390944254114141624,62275102542224527775318358257194909767260492939648821756204494,343792000092648226099636637260227388992290161202245612877613351573611325035988,28272788618431853952226511435395567912895688419434099908753001338345625050,8544987155879628549343546926448676576270429892972616362334731971985644128268422089222897405826559]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8640644636830701846099534949012848044364151504878501753166787210676011277907063589982005228732723985350666398221124027765975317719153746759499065576048442764154738138455124518510078242478763761645923786327730680100843172275333616429790691369491232812241398076830444146218344246607229459812468088196182730445606314368022217534881557517754997426989223020541878536610637967321620688434187663533433283473604920179345885225949433811991387033095201247677055266979665789586083206679464468596479815343218618791474577752982035776304118106367465620888312254044233373305337672966948383325989951585545307222255710686764824455290532052315492179273969425714913053867222132585608514945601362950179244759080170282742219504175050884823921797947366152182848360629601524877145615196175168562667206656485790684908084643788295480811037190991431086933842381628277984409059781083937002415467003127055228168328695524028131908864189074772943987105440607101832314562298459285383693408941941242116237276915433371732709631517730138126660075207048972659116719400761131131780599501611384709018668495318461230408301757203660167626217434894549690839652829104120059621164624843729484031381013347467550380713895318844954896738049213622294950025286041652276537198501462360932730632465114656248345711780693124519690748739985228825842611478993449853019882349581927577988372259364015899057065864895981101313340273969982912253653871337216498235519557584480768237184067553367836354672305712835935130567261900222574060479581827027940588012545150563530765608076594123368711517412709081642873692660079032696717043167731822791008970622880311976762669904864533602152354423843005937705358938422238420785268060755619392545104759489889699945969005139198977514284914506757673109973586760148460431569144736674607938816583620687358291604534530699850989413797831405755268753320558132817603715914345612683658681839450073142818930489342705529043233817573362284365289966780911730278502929954865964244061271086975414354529557108316417199213324141187463781696019633601507082109231635876113795859415833929745333392944999731239230602966199381503696503549111375537590336969620422590578475159217272343053007528566505821445380980802783507312012874609553555519556302321517650867472199335254540630963859609463224017717933350480361114445399068230763498745948418206021696500697778865778592993967859220734331477852085225555291223518112825719991545988453003007361768937896208269290010999758904146684259985197741481453148219766961741208234088232248421619299830493198345630812533924908838167478644085567480262414461269830737742425501925475977203521287165171995837231553841881238936519916433265306974156829475206554292042280424990970706918609383361941838473025060510536631676304488651163259040226124189558112261825128338774627042718406308613334380039394401345904491353878736415095981798944129279619545855967129080569795298540260340178514397561241956535966025425387892296588338199314458562347665889504410835036779503622244403390530633994824056371590529020710348611069706279553075256831441415440198470484330571644478834585232308844017607400547743338413376755790491265752183205815839344180975596913015741221754336270903952143858698460052364335042194575237316283192676039676550095740064670813645)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [275660765694750342608229915,7576912395998148305043753908404196799745995576012914333404,224885881487146087343691485,7552694794671081210812156661409537278904421013193765295895,33102734679071863861594887078876952,26861197685253102409499,85080733895756500629881883407323928358,2337507670653596706383847397171,170161387038329267855097125557329794869,304671740017608549830268734,10385831793732464303987615941826367,11329769578759251803705185747681471142890182570,4561089899910354310960429506114750836022406347981372725198,421297380602834432605303994348579167041626337074099364616849364957,307094610071945784262989790,204718312676459485080415180890381096928,210375525024782773476136929,1742394607262351078466955332854769214035948,275662536672268804435384301,275657519067782373536700400,3451291181574698092926125062590981627153816593527104752835946597357555,421299188530841634715796202903566182049799121460458883671479588855,28272909938198484896669701047406848316962418504448323968286196790373685241,33649293250804241831933,11419337386788614382569892593834006109931509759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23044177156073338508452586422824623116840853248266426913955980270515963996933396302380886376149939983388342939689578134938294243708923002864329004521450553108650363016410303693903350165818393802712010884469799226371181447554398875411868040805532281654169079505226706790516309772244303285024710562895791854548299110601546606170849859981098613386831723452381552026158527419309431980759450970554731884601410115457877206171724457719066914964348210793151172696772576341835602105137700914693962747216834861705799634459990142040578651775555852029041079473545057753125173859719045458999177585829169711666224216184771060641664914467949363896569725879404512956909433176718750838332638582500938628376152210549099720196906438938084261514353588981496352761308116309337876795819098922746462030621378460292252194491086349019901225578376560782022703437135002299496376625346339519752588601794471129126042318426430202519126344303372340941702017142832460312757424464963635549639449279432419690769225564912344835302518925236547555349736275996065779010567530286637429838381957326752973044418190724960819791325893479585903196846326972684973693209286580975390655877936472716838769316935873371120604225479778099677272239569696796051453372046953350328049996499836697506695271634775574085239118963770957993655603403699325536152615210356238911757243566394654503485547124260755185531746617707068282834683713816343739699452361655324136992152307258333448093428895808542788184261243689739891717567276742602725491851705403770901297500370422795329833300561764508195567944257102671868919781762984216090474093932347359887952312573963551842214786893502742682808381834594243388503730443188890253028214961541590436012709515810856742446028693369417109728811970232000744134802750834625703841064925431413454411990011245490176946476902425573607199995697147226367207462557180466987995985072685753758108082971546074037615506298913730977571135813979020802538470178336018611822153308651404334237008342603640011144792912081290140603891416543010958867437461237281419099711503243471837445354641830271955648823695417373495546511751034026674664958059550971756481644848703344159303271480313935864011178828565985495381716456560720364061909722562147145714978412021255753047924803880732143407609839561211282599605871511783851666992296981420395453920312112988554163447686817795936822323973455002260581126453433201721426057615802163873079913126855426378418609829772892029746750605727137753998354481798567238864210802224890917501899567723270151763831409951129290386898456090076665803561636033656612825764947411041071699583279642342959011160886902450729843760988741861947817863771109614151442793545972333603217088662852453229424683256563081101303656542824656439300853529778317553743475062151932323607945859672688960451049071454665536327377028768401768962991359967223761273993603816968008921373843136840182593012727244319014896175517659793061996016775049286908089339472)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2337507670653596726175056697344,22716853391916786698027702912456706,2535592584787088897419703752716,1208828532860548021613115842623040558798875,921959814204051972555771734071733675455733049170532386,51428221571904121727907821812895397454148415251707918317557795,51428221679657714445040632166216672800654529724900512846092324,51428221643739850205996362048442914351819158233836314669914149,51428221661698782325518497107329793576236843979368413758003238,309522645665370691153434663,372358007833314454061357096,20771653705709708188312412492732457,301054999191141112865396778,305890554174958949322233899,3723869934872273476860874758188,3179184781248035068031240804397,9817855003816565987181850761926702,2227012525333085255161445475050470986946608,10385831768339709429784969992771634,10142165521884764038231549381875763,85080895838114635157125884663571355700,2466261898843615314620559726648,2535607094700216794651584960569,10385831803403871311273408169547835,67965491205783991482462802275167023790901988366398,487106712753376243903302560352431359797584140689953768314174118203,3763488853160777663870545041724,84414172420100960024646239719670454589,26861197702846362196288,51426725799382630886816139276911159189460166427287409038498276,8296492514830144825862346626189842268800883173,309522350427358332196887015,51428197013062255850515277818959041730150884287700464278215144,3410828219487948683892529134339019173430639645759989127095467641707005,28272963839987050855049844068259063697600514672200631324017322324141578751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2221820492187442895842338682894718400449101322578713776306256956581173322610897199768038800922868985687672087757936443433558826577194203021815972463571352637109223109618748785533917966337843511450532777579830949202821588127819028318102498962117906318775927390789003721423148139695100112586300334136253294147333780157741250160627649837069486451174447175632980883336620787247243981152344937033429028408121431717096795594673075844688856415499594579420541584383486427207541378547856111847553592451893217611245920842057688907204624571692057910699653904499179393011442782657105027093981603673408499143806595813807908669562606333495677021130399839343567143159057387210058539607405550068768051655021714686081294753648051197699245796834194322084925194832207623450399920820661309439752326037987730749881915674368101517060655546505994802009376490803382115131377229321310867324931609860004679606222401247529859951066989102589713355379749809583050157127080941216309364589074137028780679443766686974701444934991538658980424178018942893252397142107785892435332195199170366656377866785584762253390122774668874690649577427576832508963221679434730708165306203006317622987045931603540341019614182948980110989060148225289701350806559685917305309098950140733640977384379584243144667725989421263415190247980717532015356827645961839890153501141362300122096276261620639208153819891063269036467276579237677204311325795982706683953936269157335100757689891048176404227347274423885560438680617137482389559438323902334838575175371376589975100436630404585502991898025782599392984077769479546143750445929881749913159829067409404120084940688816761497148386964720590683443784764160924074949520004472811652466324040626711841664674623336529413865820596561083607212288243833363009009901849394222205676214582228711457845020894936998245349045790151207962574738801972540318008718052752226409273609455960834487726795660830107590952573177537546958524881654679444573396071690456041114275948876512749331214477039927845062990366586824903059897539347031362741308098477027272871045955532447835678445242907331118636472778680598319982593578193041895293506980835176773399235156902693761963715401615702277819962255280522489863122353389473253727828705743028023551873984715035943629550271060080399637993675763061641816239035072347395012194871582140166033624301990676275555645550266973959908998523711879862599186480890116332618453295293023839662040427961091484850463588295146176499715119088672171919411898537134267151565646962040036861520499820195079325814081706150889471831832205824648348320541447170088635559026370675175514493870415891646027488772106142075176515373614333420696539526790917069503823236998632272412356984926574098671549591350833976009530781657550106808529122077940918713759125323994123115153237623455264115494538055408407329962360907644595772383190647387553349428277534807495006577388147467800755354831974680810636121492346062550352578397771811824390934566050559211641410614361255976346817060273173055985660599836011920824215906157078127727216766422606923561625476302)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [299841053190673176907651690,299841053190673176907258477,4129919095638926508367939770990,2535607095586795555852462758514,3723878398533872699523302988403,276877220794718876200475252,2535592584787088871020418603650,1393966071681293520878488742275641766779525,2535607091896960308352077568646,2535607091896852204368834632327,469074434423568045751540360,6277859087370587183349165289116547336947256004987223055030,766317930808404548269750624480128559669124001913150135,6277859089928215048678245395972995794200751289385105005246,10304464406750605471758573379033791,291378574471174721038064320,291386101679595676981664449,291386101787682068038556355,6277859091755092095341874043727601835096105063955020683974,276871464419665971246406344,19554471397849644839909911040498378,470299593630182313946127053,494478110022474897440250574,286549217611358059267234511,149555999888498851711031862356509858512,4050764683650226743725462723282,19554471374874298144457635103382228,170160738060650326442259414433186323157,156867484368849015726188503363394869975,2525695109101831875173613771483,25962128096456822802554303413787356,25962752094399687247816815367068381,8296574195227412957233652043106369913312254687,15091123008167146522075523541244640,479971000979847245467556577,489642407536764278865205986,493269185067674557594016483,67964554416604606183363023745420819425160864537319,15091162627084697228513195717696235,67965401899367327918399326068795279026128293075693,15091162641593873603720533023464174,7258455645343307205970661746864238077417495360561266334449,18599834260979230348317324145848070723873839862,123626804300519518043879131563403647741,556763801208720164712318185712098484425285201937603343,465463891144471695371082517,10141848597145005846677942694353686,4129890081419255752868895169304,309522645665364093011073817,2535592584787070889605378644763,1383028511734219471635802303625986047089438,93547434923583779633946754906207371077394342517546,556773669422498217584055843189779081102844305953528638,3070215825937757376390993582921,33945864616761186130765,2525689065358411640962128091982,15091350833870386534664285957069647,372367600356436358984768336,123628508310094459252564806285577919315,1257864355311836881521593850708,9817855003816565987177447614847829,85080409416816924345767013384495045462,170161873984522016918858897865236028251,62072543049403409747326169162129371614023485857292227506576224,2773053392567967126222205524833,301055737060904061247462243,3070159005391055660314035788651,64482950115791163874569892319010045531452783902022512948517787,1137466999772209186710606040984872131679008686644272032,3801447146244119458,766317930808404548269750604561866460550588540101368741,231612230569055002000133085421409049441241565459881554193374828137743247514575,33945864616761186130898,36750364191115850882004,309521760077504773130820570,34536232493510022732763,20771693319792293485995142724525023,291386101481437293377362913,170161387127454905612310967599140510701,305895277352188715722415086,301058098604442270134246384,8296574192564413676199623528635435752535628785,84416120086082913803342902408424954867,170161387157184810844229626949640461301,6277859092851218323340051232380365459633317328696970091512,2466254644403037800103895964665,170161387157173930216705258277973072890,301056475002731208518736892,9318494848278942202388741815980011038450045530250297646079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 19300199052018127803254071006230147502726357886752267718551132920015165986208459641485817284556894638076186137900879565792839395796373143021088904317715486593145202249878772247606892380500720210899262790441184768852329871947870094570114440503708414542371849256155022041249135771448571779103612884994172767985689479907002884488585509808280955157785706436337421179839105228239755729794429186890632852595482798432476354457275043554131378348766966592720700658086865642287289610176095505724190579551068859889626782165532144818970878459566709028545196205456237614191726161610539938202265907826882882242947867351750301277366224970080846172895780647808711441914514174245795673760619138856770475047846980192595268746555459728314874863232606624018478334762599413966296143740059717365599199332517744246097124962707858168497216444815744575513289842918641848919550304077329100271732581519635364332752928188882625235220491198360552799597952534523292008303330164898005309058564596700416236463769151393705470025559146063569709768477121504298391500347686076351758776231611286012428207697781824007244963757340600220256273034221863604223860796205079333621429570438695555845614464473310230681180777814416199979046126213603562293147794689553559452372773200081589253752962590708039689476250341310311332698666327748713341085232992572986230146947499598451479677560588687083688268429538461164366636945940187116441062524832478844333118957130844606252010690023493602094562973558477306595314979256892204066210704228363958017095782496174097857217423261760499109823519374454412289813147512470262999990574295110506477894325015423365809298565094205553990054441646407545643120927568672350131930371802812214729425531296281443388925202068632449271122315552826209687827546107646787416286886683937909467844129852479499338928100812517479643134869375160272064032813505523513391494589773943175297250340215625117826964793755274962633156691087762040544604128735922867620488761973555165469362774278539838725557774267502201497542898682842408610163659456801549595821725855610270826678067323429192938319365998090066471032064010914991910112114378905388555654877781981169078056271369767175066162075375388394776948709031701205509294009582547715508689370555463325764809155047210114323979600325710582945017283146589244411833353971190032274920146807010533972981556524637425983350322317939010103633665196276406983021750151623389966323573472432468727144293751633591131157250648813749157112400523225317055334441312752917826356823978810611890338272152865519952706853598370488922017772779863103282217095975485878208380579536295190361019400325323079308105831962509471518221854432332538967033664565089964525739780859861512381916082801425293972114272117541239997969985211042087619397718863684776196474944601393351900267485212235586227799924961119126435242673837040908361161577152582152043605610067972063538988992847141393094178451782485092393550915755787194658431273354810715399246967494411336376887313755282949709279586376055422181307084982394741804215783679993533706599701725637660247559429014175896318353688464132115634951357713463050257543903677023849914911388329835479149569795824347063134951662058726156523799067459653576788661324277534175827901593710011012722099746077142090605524904291674991813895260348669268446199193732408389433546719355829930665328092870210916180427112429281420)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [37635807906653909359617,301056917940763958685015043,13827474786499672842084293408548639152314555399,1393962083753946955408824675698277474966562,307100070974990454456392741,282921849910747035141479463,20771653708127116889447347487841322,301056475146855192687615019,6277859094678095370003679880134971500528671103266885770286,3050424504739119251528302042160,306089561784857590974300532412446195938145918698665827141965061201,443703226391408370226371666,3723878398533314187198811380819,1012801296524317653968017120722227262463065,152369842265941855986971210601508250025752828091491,11419370059878419617507048166926647122424831095,766317930808404548269750604561866165402683360748543119,6277865080990987562770283651764395036084188633283398802577,127330170300718196175648956856133440942286647351882395406853072307439858412533899667971290,1897362868478950235679906123505864204640165337998480083698832985773109797532212456,421299188530832651230874559027414705644270404650525321687926611291,1897362868478950235679906123505864204640159893478094329892564764646821430081363306,127329866699403760437650484970524218976517210203015377808999006571817086550585913975283136,28272950399513259553069195547394874471573501790921415756301755018223328758,6277859094680414946981389330951448213435968321782430342655]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 223731512456198984588531832458464798531214760439863498579581119212408302109657062731451917827256005689552372431114253886920413633229868704311770032800470177258377283186845907052311665294564186825235945949412547607678039639741779770069911001138381039968280874497039180542591863201194421474385493566494598837987887037648073600429561539966631579054749948024229119164616614445392389575092107229542253219687788761193310593677628335649807698250071925121736396736762346205580222090561340527103138482688553802942766507770235725419098137592849420586811807422155902369645479153761511531032252098314822642015948318798104786282681815276622834448274767692001152881463299514193236096073676841538415045919260953447663281889489722430504867638467906828864286780388957468166843003764788838285904056370084210327135837048426234690456507007764477806449319014074837996713057741508912730801579562860425701944234186932650482960163491686601606957291243772953411576741983719536451038523507635077259730519832628254318202835355524562071265275361643197013453594026747878979192737250525345560078654583273583458555054607958365445861462423835127276554236403814140016800495562497118969727753896529412563140049402903373436933137596791445145691378367969657102452194625612290983659907758201638572086228651606125729307729791725494380353812582731469885276732285546893012917798599715204668913820802052772984547364537808842015042984954932646895120134906550665395313582860792902255855840970300845735483260128138579004659887447448358074059403392474651955970824033160644900081835453178800412951672188331401452333099611335465803385374339694484656348995140377420986536948924008478745683649662331023968800353362375049830070880558848599234913601992847649393426596620642402025332957663471803757481762093821620961283942275475744408000358723319712772226322085063197482516674777804114159453559958782295611654722637063773501767825591533680568587893528650669970366852361635615109219539091928949010713423736205421408503278910902529319353611378784464000994910523676100319967791134928760382748971508550922571526225517907491234005424834293865124165837784521896829398096225041441735291631829958291706234059679407269421876017935537579024137969958716578166113280560396177839119572550114079506856547922992303458243613939653777056258993188880626333668701113865683211575315957490999669138087102997237472941660724145306320167850764083293217197796748368506523874313032795210598277839160068266390218237153582178333956158224368868407140306157501181660967332149264860628072373321422432994908091791401558052517617197108194107012153222137360568349307551274951441802937083836517739363749391155784371072764339323388793470644962646293932583991901345338420197465446148898309754303615058758602994165554396253227614170256528507736865027148900748302938042601941336585991101289713988017637916856421603610679650112618008907714862572318293380235329644691124671897808401359712550261891154885721578252784608468325917714604826659683442156277360051569387663178)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3763492480381408793662777597560,36454117244881982004859,170161387176978552846058154231263469201,152369842265941856717296382434556239656734931459732,2070082396070498716730705911448,6277859073851429407316529730372672893528703059705155853981,51428123552052613376094670408308432071692925726177595577638558,6277787238122951318776294182855775222785720931308803497728,6277865060162135914694882692665747699423951570404851884003,3451291170123915793817518418925969181281824960854270537224726219366399]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 692644204601261237019025327048233542212379642105278441309505533552069502464938973035281732070641095215784522797443825982584835168362189538251792015518550693862122183708310905392581858842203731479052973967538525310539392073476407115384992579249745218549208024451112044235602246270029713696458339657558105510920763223261865851775511927941267987722787531105541589875952948614950127122048896563042857595378408770100760946054888620284057590211441795615385965786801046932025096970366766376068869146445288645199349813178906776308227755644107175230960863115060410594914224501048080661556819249809557807816871381486359682690457197752906806602418814395771609961206160968048831897820710168294348636657714263212728819803651157486333870763815721377725500921225267465200546848692412100511187558980290932712057010307172700399377333045942968988636024436047065223965178071020874690438019150536568395646066799029405017217469408276361387012722556516424827031881568684693443905194081649184487808817747958003975659693714710924343181454793598087964236663739854768309534379930885430394998532437081644630335666475732699452355309841363073299197941133274547109172587227071501435793060275938004518936029359210678526929503322779690130499946779946917797274067867598436000103672019855071238607554262527879706905116869626481704653135152755301912552431875783143329778398538317767536987474538787462776262008946765581703625364636394344134075392736370900994681697673208746925396988954662674544717094959467125541319762450136248885329347302772082195841197585181783786440143949102983916928559530789982845154667386227536516023662296914733050990316024978095407836331428790836572231821400915099606422000487507207306585231467043943162404107151024267187175297649450125252181679328773423673752822542648634612603432535989409450332905176460785898897119747611429552433176584658994565170524216815045658286661901533667211283848598500184730188207758555347037180239680886290239332649833172908481014176135746728728755012443161120030469038299004686334785938131240619839136170527334992631781545809180750050831767053728221671281624232650186318788191880906303355231611200232411776354411319052373553087115215291666464027391268393306933986242091385254344773452218796146312252592228685876593432736264250848456908653631446593016764177734170098237666444153239039598848220565011924737732554606430223526436511441590321419380012584512209781265066588465883110345596662766460240917950218691186282067532444579342065983331747942875281553558482190763727303441192506744661422248927408413895451354933485185674411489573530112361023863844411378534157958334169539795050320425004717275296865237575127651658628420162810338363776981445935575065286068836825502333858292795674712718729877440169887733719024684420758143744619183680791027500859468728088734771164099730023012463181912504519746333711567915867873743157398047757034953067759087665702606079178768986555919372204874277516886392)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93544669288135320833709790595930874339689185452317]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 286 s8 8192 (Replay.Compact.unpack 286 8192 5893883468617354166822105960188710538936232767696007260089879423362674117911840488202698384396852259961853785252172327994076717335622061978910485216939401075564215634496009767776322920653781485165727435134929920135676428243546251620599304081678690508940135972357050413015630936430320534952154730272577326038335845819531415057958054651392686192988155703400406042984307859867536665072930831638434314556773403021739030004117981052241648200698291479753700654410502579287825173347071479119778354747870768664458739023834692818340052426932866677484087886676278632103609600457082673339160697982268813139405089564236644170374346656337874680283018672943450532376740392478978761641088960866336293832509189119367263144899010987134479721294945936444742679483918959904551569685725114427280543436601267205536080265037442576012378285583501332219422903588079291507245206513464572967485256623700683839025482696944574904477455104779837649554089332099107687536037372295085050078258553402243832808563538009670021358778374097615009477914866012044257665453263177914552437056101527129877953528807279896034151363753940880434654389418223393202896234261070956144143170148049328305360983493888957903539264127185747430024279612335591227742717499049611925228755708257865174045265571389210556900908117149807793235540464783967842264228033959719660254244455120986570815443496837654735664773670873814054092998885841974086860929364019142044234284175122883032922520011920831039923307430667642566335679049788432969992577609854467308309731241690319516310860443386483041082441612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429953852881819848682512274747669361616937352617577643245568 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8477
  rw [show get s9 8477 = 115792089237316195429953852881819848682512274747669361616937352617577643245568 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have bit2 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 87 = false := by
    have eq : assign z 87 = true ↔ Seen z 22 1 := cell (x:=22) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429953852881819848682512274747669361616937352617577643245568 : Nat).testBit i → i=41 ∨ i=44 ∨ i=53 ∨ i=58 ∨ i=65 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=186 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429953852881819848682512274747669361616937352617577643245568 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429953852881819848682512274747669361616937352617577643245568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429953852881819848682512274747669361616937352617577643245568 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=53 ∨ i.val=58 ∨ i.val=65 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=186 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
