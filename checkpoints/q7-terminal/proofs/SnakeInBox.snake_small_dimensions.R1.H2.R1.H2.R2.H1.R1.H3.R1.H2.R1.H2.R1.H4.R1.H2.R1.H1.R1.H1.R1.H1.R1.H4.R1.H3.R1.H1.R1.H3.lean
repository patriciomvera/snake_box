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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (leaf 10939883651) (.fork (leaf 58638879653990817760051331) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 81922811273347))) (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 39033266823171))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))) (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 81000834017453136196747268))) (.fork (leaf 86321394720901) (.fork (leaf 95118293082253) (leaf 95118293049477)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (leaf 14844816416771) (.fork (leaf 85222151577731) (leaf 7748434236364146507923)))) (.fork (.fork (leaf 1220629) (.fork (leaf 46730922074131) (leaf 46730922074117))) (.fork (leaf 83417800140907063963435012) (.fork (leaf 86321931657363) (leaf 117108257235091)))))) (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 86321931657349) (leaf 117108525703317))) (.fork (leaf 117108257235077) (.fork (leaf 117108525670533) (leaf 7822230218758660702340)))) (.fork (.fork (leaf 1237015) (.fork (leaf 30238247673875) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 47832447000599) (leaf 30238650327059))))) (.fork (.fork (.fork (leaf 47832447049751) (.fork (leaf 84023517438318590189256710) (leaf 87421443301523))) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 1269787))) (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 102815008792731)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339))) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 121506840682651))) (.fork (leaf 121506572230797) (.fork (leaf 121506840682637) (leaf 6936696433977169445004))))) (.fork (.fork (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))) (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 18144022421519)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 52228882882575) (leaf 86440483642843358226989070))) (.fork (leaf 86441664369572614550798350) (.fork (leaf 86441664369572614550765582) (leaf 122608365609119)))))) (.fork (.fork (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104910))) (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 35736342749209)))) (.fork (.fork (leaf 53328528793625) (.fork (leaf 35736342749201) (leaf 53328528793617))) (.fork (leaf 53330676293663) (.fork (leaf 18143888220177) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 88521357631641))) (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 123705863954577)))) (.fork (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193))) (.fork (leaf 123705863905425) (.fork (leaf 8265006124671624741008) (leaf 124805644050563)))))))
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 55528088969251) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552483) (.fork (leaf 125905692565667) (leaf 95119098552453)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 8412526037914533249156) (leaf 30239321546787))) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971))))) (.fork (.fork (.fork (leaf 56628540203047) (.fork (leaf 8486322024707295297670) (leaf 1384489))) (.fork (leaf 57727112241161) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 6789194545579406164104))) (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 90068884532266470469812234))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 97318390292645))) (.fork (leaf 97318390292621) (.fork (leaf 130304007577771) (leaf 103915460059301)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 130303739125901))) (.fork (leaf 97318390243469) (.fork (leaf 103915460010125) (leaf 6936768500368374268044))))) (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (leaf 8707709976289488437388) (.fork (leaf 26941189316623) (leaf 61026184060967)))) (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 1450033)) (.fork (leaf 35737416622121) (leaf 26941189333009))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62125695688745) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (leaf 62125695688721) (.fork (leaf 35737416572945) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 132503030833321) (leaf 132503030833297))) (.fork (leaf 8855301943827497287824) (.fork (leaf 1466419) (leaf 63225610002467))))) (.fork (.fork (.fork (leaf 63225610002451) (.fork (leaf 133603213598883) (leaf 133603213598867))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 31339772715033)))))) (.fork (.fork (.fork (.fork (leaf 66524279136297) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 7084382990303170461848) (leaf 9150449853405433594008)))) (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882))))) (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 103916399599773) (leaf 139100906021037))) (.fork (leaf 139100906021021) (.fork (leaf 139100905906333) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))))
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799))) (.fork (leaf 69823216607263) (.fork (leaf 140200551866527) (leaf 9371810785588483047582)))) (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228421268019740704) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 125908377215173) (.fork (leaf 117111747289221) (leaf 125908377182341)))) (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13490512007) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57729259986953))))) (.fork (.fork (.fork (leaf 114912455614661) (.fork (leaf 74) (leaf 202))) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 44535388921925))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 44535388921869) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (leaf 130306155323595) (.fork (leaf 121509793849485) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209))) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (leaf 132506252353737) (.fork (leaf 132506252353681) (leaf 8855446076609906966728)))) (.fork (.fork (leaf 8855378520966094717072) (.fork (leaf 8855446076609906966672) (leaf 63227757764691))) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651)))))) (.fork (.fork (.fork (.fork (leaf 133605361361107) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (leaf 133605361344659) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164))) (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))))) (.fork (.fork (.fork (leaf 9002984002601856041108) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 1777753) (.fork (leaf 53332287348821) (leaf 48934106603545))) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 48933972287513)))))))
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865689) (.fork (leaf 53332287234073) (leaf 66526963769369))) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 52232909840411)))) (.fork (.fork (leaf 104576584825608357357961242) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 68725718605909))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725718556749))) (.fork (leaf 123709890978005) (.fork (leaf 123709890977949) (leaf 121510733455517)))) (.fork (.fork (leaf 139103053766813) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 53332690034719))) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 9371950412022486253726))) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 53332690051153)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929469984315408416))) (.fork (leaf 123710025179345) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840))))) (.fork (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606032564387)))) (.fork (.fork (leaf 59930430971941) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612))) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))) (.fork (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (leaf 57731273252903) (.fork (leaf 131407277777095) (leaf 128108608413863)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454243881) (leaf 66527500754985))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227497) (leaf 66527500738601))))) (.fork (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225))) (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (.fork (leaf 136904835899593) (leaf 136904835899561))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 1925227)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 109412288176133265261609002) (leaf 9224444023324234498218))) (.fork (leaf 1941613) (.fork (leaf 68727060930667) (leaf 68726792478821)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))) (.fork (leaf 68726792429645) (.fork (leaf 132507057873125) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 130307900350637) (.fork (leaf 139104127639725) (leaf 132507057823949))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 1957999) (.fork (leaf 62129856929839) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897071) (.fork (leaf 69826572574767) (leaf 69826438324327))) (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (leaf 140203907735783) (.fork (leaf 8855513644349823500462) (leaf 1974385))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (leaf 8892402629997261095088) (.fork (leaf 9445818464107209818288) (leaf 9445818463007429755056)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395))) (.fork (leaf 8255348851) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))))) (.fork (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (leaf 16309182643) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 68727329415269))) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 139104664576229))) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 69827109511283)))) (.fork (.fork (leaf 66528440377399) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (leaf 69826975260727) (.fork (leaf 65428660215863) (leaf 65428660084791)))))))
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 2039929)))) (.fork (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775325369) (leaf 136905641238713))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443))) (.fork (leaf 140204713140467) (.fork (leaf 139105067229419) (leaf 139105067229403))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68726792364093) (leaf 114852675792889672658419804))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 9445872513900345131228))))) (.fork (.fork (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212))) (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9408965512754617893054))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023808609))) (.fork (leaf 70927023808577) (.fork (leaf 70927023743041) (leaf 70927023611969)))) (.fork (.fork (leaf 70926889590897) (.fork (leaf 70926889590849) (leaf 70926889525313))) (.fork (leaf 70926889394241) (.fork (leaf 70926621089857) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 70926084087873) (.fork (leaf 3187075) (leaf 3195139))) (.fork (leaf 3260675) (.fork (leaf 3285391) (leaf 3293443)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3326221) (leaf 3457297))) (.fork (leaf 3326229) (.fork (leaf 3211543) (leaf 3326231)))) (.fork (.fork (leaf 3375385) (.fork (leaf 3424537) (leaf 3490073))) (.fork (leaf 3522841) (.fork (leaf 3277083) (leaf 3326235))))) (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3490079) (leaf 3522847))) (.fork (leaf 3309861) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (.fork (leaf 3195179) (leaf 3309867))) (.fork (leaf 3359023) (.fork (leaf 3408175) (leaf 3457327)))))))
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3506479) (.fork (leaf 3522863) (leaf 3359031))) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (leaf 3522871) (.fork (leaf 3350935) (leaf 3375425))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (leaf 3227973) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443))) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3178833) (leaf 3211601))) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359063)))) (.fork (.fork (leaf 3539287) (.fork (leaf 3359067) (leaf 3211615))) (.fork (leaf 3318163) (.fork (leaf 3440993) (leaf 3490145))))) (.fork (.fork (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3391845))) (.fork (leaf 3391851) (.fork (leaf 3211631) (leaf 3285391)))) (.fork (.fork (leaf 3309935) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3539313))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869))))) (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))) (.fork (leaf 67) (.fork (leaf 195) (leaf 1138823)))))) (.fork (.fork (.fork (.fork (leaf 9664782352) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (leaf 12214255623) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 123154966773776))))) (.fork (.fork (.fork (leaf 125353990062096) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (leaf 86871619387416) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 123155503644696) (leaf 131951596797976))) (.fork (leaf 95668115193886) (.fork (leaf 98966650126366) (leaf 100066161770526)))))))
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 131951999451166))) (.fork (leaf 136350046027806) (.fork (leaf 139648580960286) (leaf 98967589650476)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 116559910174766))) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966))))) (.fork (.fork (.fork (leaf 139649654702126) (.fork (leaf 100067638165556) (leaf 12080242740))) (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916)))) (.fork (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (leaf 138550545711156) (.fork (leaf 139650057355316) (leaf 116560447045686))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123157516910646) (.fork (leaf 125356540198966) (leaf 131953610063926))) (.fork (leaf 136351656640566) (.fork (leaf 138550679928886) (leaf 139650191573046)))) (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 125358553464916))) (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 35] (by decide))⟩⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),⟨(m.upC 10 0 [11, 26, 42] (by decide)),(m.upC 10 0 [8, 14, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [14, 26, 42] (by decide)),⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.sepC 13 (by decide)),⟨(m.upC 13 0 [12, 9, 5] (by decide)),(m.upC 13 1 [12, 15, 45] (by decide))⟩⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 10, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)),⟨(m.upC 14 0 [10, 6, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.upC 18 0 [19, 16, 26] (by decide))⟩⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩,⟨(m.upC 19 0 [18, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.upC 22 0 [23, 18, 6] (by decide)),(m.upC 22 0 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩⟩,⟨(m.upC 27 0 [26, 31, 11] (by decide)),⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 0 [26, 19, 59] (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.lowC 27 1 [26, 25, 31, 19, 11] (by decide)),(m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 29 (by decide)),⟨(m.upC 29 1 [28, 21, 13] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),⟨(m.upC 30 0 [31, 26, 14] (by decide)),(m.upC 30 0 [31, 26, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩,⟨(m.upC 39 0 [37, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 43, 39] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [51, 53, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩,⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 37] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [52, 61, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 50, 22] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.upC 55 1 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 26] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 26] (by decide)),⟨(m.upC 58 0 [56, 50, 26] (by decide)),(m.upC 58 0 [56, 42, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [53, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨(m.bitC 0 3 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 9 5 (by decide)),⟨(m.bitC 10 1 (by decide)),(m.bitC 10 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩,⟨(m.bitC 17 4 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 4 (by decide))⟩⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 22 4 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 42 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 5 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨(m.conC 4 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨(m.pairC 2 0 26 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨(m.pairC 11 0 14 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 26 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 26 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨(m.pairC 25 0 61 0 (by decide)),⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 26 0 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 26 0 47 0 (by decide)),⟨(m.pairC 26 0 49 0 (by decide)),(m.pairC 26 0 55 0 (by decide))⟩⟩,⟨(m.pairC 26 0 59 0 (by decide)),⟨(m.pairC 26 0 61 0 (by decide)),(m.pairC 26 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,43759341570,39464439811,43759407108,39464570885,43759538182,81366276542472,151735020720137,46182978195466,327691245096971,327692318838796,433245435105293,362878838411278,433251877556240,59379265671187,499222576205845,57720213527,53959954456,62015639577,57718050842,62013018139,178140481753117,160547220000798,195734815412255,230919187501088,195732665831458,230917037920291,459649822396452,58794086439,63089053736,55033827369,63089512490,63086891051,178141555494958,178141553659951,459650896138288,486040249208881,521224621297714,486039173369907,25503961143,29798928441,195736424386618,208930563919931,208932176760892,208931637792829,490441517404222,486042933760063,230925091967041,525629111111746,512434432610371,244120305373252,31947657285,31409672263,31408623688,33021464649,31947067466,31946543179,33020809293,33020285006,33019236431,26576785488,22281818193,66311589970,67385331795,65774129236,65773604949,65772556374,66311000152,66310475865,66309427290,67383169115,60941766748,60940718173,56645750878,274910391472223,266113223659617,274909317206114,274909316681827,257312835670116,556419732115557,547622564827238,547622564302951,556418657849448,556418657325161,538822176313450,279308438048875,266113759547500,279307900653677,279307900129390,279307899080815,261711418069104,261707123101809,560817778692210,547623101763699,547623101239412,560817241297013,560817240772726,279309511921783,274910928015480,274910927491193,556420268658811,556420268134524,556420267085949,560818315169918,560818314645631,560818313597056,552017925607553,552013630640258,4107749085576597636,30507002302834934255472677865918597,25962752060549764190518612958613639,3723878398533908715133967536265,35421856170492501987467,220051064661213823012311180,374793864665728548109258896,196734912055399041382967610202922291346,25962752079892577304352679485509780,25962752021863695240977312612389015,23909610725211147210906,2416152732,36780085407,38390698145,40538181795,37853958317,38390829231,41612054705,45907022003,120959970414772,120959969890485,411265404080310,411265403556023,391706724319651455163306168,31289353326164871090361,33650536567599693697210,191337842970813,200133935993022,186939257491647,472847183614144,481643276636353,481643813507267,481642737668292,222127925072069,508035851194566,503637265715399,25962752060549764190503219527389385,2525699939344351588937154498762,110876397775,473913975381508598435877072,494455678061052546466844882,2525699944067294602927847313619,22068380863841420033864592079065301,116243075288,461828554846805749273661663,295010370147117758516138209,33650536567599694778596,116242747621,113023684838,110874038503,101210362088,308311653576219430940381418,113021522156,478750269027835068952154350,484784271504135513069195504,3723878398533872666537954611441,2535609512110016986025940717814,113022505207,37783417958417406103801,470287788290532664729211135,67797605706495997883648211980384342276,604411275099286884482646306721391148404997,3723877189608053071708579172618,309521760077484981921517835,111948763405,2535609513290716715134036709649,111950074130,3783299521305122734857978089747,114095001876,102820974872,284125610047548079492993306,3367459260879326734260856033563,3179184781248341435960600039709,309522645665335495506235681,114094805282,696981374102783336584288512231770889916709,37192960000856571285802,37488324078818037895471,3733781915305984538622387294512,2476152119350389026202514788659,24501695552863879513411458949484853,23203690671332491853376231406244151,29856974740725743986936144111046969,3793203039553154298817187156282,308312391481982579375968572,86177976637,3080073407070967122474071757118,30506011840789780536712606355067199,115170382144,461828554846790351815905602,30992789678531565876414272769593667,101210689861,70457359891139638563532955323616923976,110873776457,86177714506,115168022859,23204007592447390939370032240038221,24502240263406274219370601326874958,3733752895034952956850416652623,22716853402797709424417319644860753,3783299521304960605267365433683,455783925748717205942374741,25151445798269497118827035401425239,114097164632,29856974740725743986936139279012186,30830530399284500837753653671137627,83492639069,3723878398533908723922275438943,3723878398533908688737902825825,25151356598886822673028008880935266,309522055369566930322854243,3783299521305122776637540634985,3783299521305122741453168021866,28558900509164714133691707108659563,24015403004544226548948421135438188,2416744296976998106867177787757,2773092081588683954088936247665,102821302643,2060125676673734074760981287284,30507002302834934255441881071325559,22717170333585490824875045145940344,162184964378319173067663356096038965626,113021063547,86177517948,374776154674522877107835262,3070166259093691429063660081535,1383073708244919693518825412262765475565955,3723878398533818651929728487814,114094018951,113020539272,86176993673,110873252234,25962752060549764298607203038302603,302259202175810550217937294,25962752021863695240977312612127119,461828554846790343225610640,30506011840789780320504639868670353,696967412583903376551116235834102146797971,251480184924657299323392404,29856974723800044570495402229895573,3733781910583041515824864039318,3793181271361012626553895588248,116241764761,30506011840787714231125196656087450,2535607095586795566837647446429,309522350535497500080345502,34831632655246777520544,111949287841,23204334447303388507430738125689250,489630011036498777707057572,3723878399124258614864468775335,3783299521305122770042350178728,32470161148251430588842,99063206315,25962752021863695096846731642180012,454574999821002989960434094,36602447773617727246768,26043881735241000870702729293337015,116241961400,277154422952952319776017004200585204157,4576057476125528511,85080409377227022047767024733797716416,2476109802223759500190170059201,2505820363166608626787749040578,220050178208687569570337219,23909772878986988360132,32321614270791040504262,470287197922664710911758792,295010370147117757173961161,85080896402675740690495679971961868747,33060384698677232177613,85080896402675740690495677771059335630,374785156793719442012574160,282920816586820933505389009,2515763782460643922598067573202,2377097571032919189162559148499,2377133843235266637691430244820,278084522940494462989242837,2377115705658155273132728521174,2466258271770738336373847757271,170161387157173928150219480681946943960,2377115705658155229142599733721,2278072040624450910164612682202,1393962083348219515827364025311779136082395,2466254643222374047011697201629,33945288098829181194718,309522645737445879256584671,406215605132538870822867424,360275538129065881879253473,340930363831955191593767394,442485446296811935570006499,336094069753274360757031396,324003336069812544786797029,442485446314837330271343078,423138205676134613663027687,308303831273901288814711272,253902021312832249476518377,253902021276796855387787754,2773092083064675681564833223147,8600633083084024328786146398638572,67796956609947007405797159546214552045,493256788495342665231176174,493257378863210619048628719,4278463442890525758129441542640,4090296556919147956344774660594,4090301392622498481251604566516,115168219637,4129915476241102157048018440695,116242485752,105504936441,475123491568991181428036091,106579530236,489619974782594029768020478,109799379455]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2705984325916485647400694497990788663183733594275877589274843195619261525552574407897233858068763987976555481871797761166164941276655586289575723481777003298001230709078306722183146769467847144408817027180919767426799563509995176018905729648764045037446872901607853247783494432296656937650171742003369033895396337593894906975985871727677211504415739144004615469304550880303543462347748693054747788888805852671038983889764428509027238692691086739968386298044847961715285701985527384986075780512590850441301737870517910915590780986471778653479737162695513623233637861102628526053780125565005979000820569575211292486963079795167663404206140972319409220649234560778051248505642883060710356744989171011414322253058637987433569149504704129864819585717797407356712874970968575114163021052532059089127719227464166445755333490304263652946001387076609791437256570022228450784195543503036401406992220589535970990643312432039034090613306501694756934306390696746797288071136455072117921311407416607927131664450797168567931193209255594345788447873893061369174923218498988497290274799672919450871363484441446889781653446304496505820416076572572016618913645898554122111644390322550791351607171183999264353980753453466673569139279400201076204061394961301348949434818928883472706141580545909684524474444062164838690893005048050214497652572407446663109465263703086776481527615402321914963568932183541669216171005376310724283257591921567384625551700175858936206115042830901485280001889476944363538947799455039292052500164768629534125622729345568001939342131671898194471503907771532572244086588097207274367227900037585675076851108023508853214405787726785296279996544673858259590376949892582492691429166348906671730810303328536878741904321171222971489197547985707640957051273191680551224744507076306818234478481881812990883712534935446663758681346425111666041731208011130973508739756320010933674638034927474429154629235404651994860640449386837094585739106618350165757119737749555755687042580639010333751049768918881568616563935051670946532894373637943644903245028664592809419079317764008758530900862404547653971798708084929053592145147381611741435064615296154542326971026323326642952496847501246843156366573053474443557742393709663473010140388737921232955943245268287687626513344469598298323848991519952038395645785192802416725020203104976987776569025536547620420471439993918418650439593809290669412110609490876926359007044951229117474126029708585944191188164009208690550829492853206003567751713094324858348819932046915745357773414761331868374104347757584634240158290436653367016902544239178616490012306003224024646445398453758555082950882693905756584591904642617518821018326571717524221491325940234582806607709638494226279967154407780678243897034325235479741190845902860932734226999844596424014230971099267728001665274601222966611724886332546850369586886189858142675116169997419445256748724053473878969095200590691194939411801761417837830085456034102768144677740794627055902915758587362810469761598570797817560186013088838410564405917291885364535053075792197154614491838609843972183815328935227590122330314101306851612121626142789557646730280784586587730129702091359707315267854033727985051362654782265230155414638037417471290789463102979291679134458543455922816184962421267625170591460751184374962347655202428931816713648320581302172491463048612543294722200351035240252131979340806763130488893609892248680678255884078898266891832620924903092821065203588689611726791871707501371809623121973806392950977783090650643327949191213806396645690338592896007889598213330987928752060251436118623127633419694956683039554021023385790226865011059327926398111883110165824198919069818109783065096740078883106139242059749584334562554103667158814332315920509257884825371373263319242601848051670490651281160660941074161879816248164970817935570156248148191654715010290085705715226311872109737203072068905276189915766813351986259475794344433344088980189760769142094430590105962207915047292201410990845803169637762648821413169882881028956763911296309699672514204014006840989442952610581403399323576843275591990585197592217589097159245952416190122707253195914829955965771756061607974883330492164770323740836726207529684874224230668301979325785579608592124639136462430882467504742053736006660606686817697735547512896079279833322344374575185265666)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [109798920705,109799182850,282920816586820935921308164,282920816586820932163211781,282920816586820940216275462,282920816586820934310695431,282920816586820942363759113,282920816586820932700082698,34536232493508411920907,30255578934535570723341,34682797512225863111182,26566446318966466548241,26566446288180140970516,37339633152164432024086,3179184781248341367782288167448,295012731618624756815860251,3723878398533530386369204687388,3819512132756705826,2317670402009005334650303418915,249913038346299138246847887147439755814,155537688445777277236280410644284052008,473915451030958104606413355,156867889997223168094216690581917798957,155536227735912143688523780867978039858,308312391481982578569744947,308303831273901288814613047,2179001772729533281170834887224,2466254644403037725323146433082,411048357058066173695496764,25151386309447765522154606459916865,2535573241531253212169137590852,2228558062140731386156382818885,2387020430027524740010880668232,27599572119661793907278,37783490024808610927184,309522350535433726526886481,19148892559436573398894741836927572,4040787420632753455921579233878,155537525879462301551354471196386792023,309522645611320897482625625,287759176754973586400645722,2535609509748491449034037269084,696982703249649489134464017534816590238301,270826244232986211777188449,2337507670653596706381431476835,3763604910925408868345193042532,15173025213057470253266557074018921,36455018197933184127595,34831632655242214117997,309518217906306051203830387,276876335278945732292907638,25151356650877569018342764038394487,309522645683378491520422520,308303683537808117436682873,3783299521305176813237878624890,28042438110221288936060,25680714168521618854530,2347411190672137388032001708677,25962752079892577412441265270198919,1862070986719092325309359886985,14929656121781454110424799922885260,29856974738307892275642698680504973,67797605706495997293460516603259196048,3783299521305176784648696468113,19230042004891512850163440184595090,1393965405119936693077053716817643965125269,30992789678531565876414268742537878,2693894148418124077380078539417,2535602256193645803445099729563,26566230119793120907932,454574999820996384031806110,2228556853214911784722152952479,25962752060549764298589608973472416,374785156793719442013098662,3070240004454149668973682397865,303470489178688600149725867,1023693657120886738146349605738717906604717,1383073708244919693518825412262762254242479,3723877189608053051911195857585,2377133843235320680886958690994,290175846811524091260211892,454574557099165003281633980,22716853402798152146275088674099905,4462595629039074310625894534255304,291376655703572692219433675,395860426494670,1782829525430318214067821089488,217632326569434120623264465,3179178727911263133164805329619,2535609513438380704522493203156,2416735833167915194939288621781,309520579395827449620632279,220051063652389912952738521,1393962083753946968705089635530011438748380,3070244839271966386558696985309,3819512132757787358,479958309151519384916857567,28558890586300848794977315641627360,2466271568626570575564973413093,302264220284781517201019622,25680714304861597831916,275661652363574724636480238,84415795567531677508404396564602950384,282921259470808294220239602,3070232750013770233668269216500,3070191646535903336276329206518,1272149491666300458289085926913464087531104615779209979,3070166259093691409269766525692,284125314881608709078586115,1187040492330027619857032717765583205700356,24014927624686742370886763183379206,67797524626382444011397843746247807754,264782501767774641478079244,2268154009510857614275298366222,3070196483124643542324197757712,13471011354342784740519850506596333034716730130,217629079942488143663764246,2535609513438380711118757663511,3367459272833249254982841602841,228514579479236175826653978,58491062406781639478676247560183124767,2317695794468731656300786225955,4090301392622498481252409873188,555392667169343382335576779598782557098792,3882326258719940343936451810090,1862054061462415769924861596460,30698553024673011176238,304682366351142062699189040,33208084958790971986739,1782829524102062568768185963316,308303831273890294772241205,302264220284781502705275702,272041074776381591135359799,309522645611279105838256953,309522645521233511772427066,20771653702080126085702002455221055,302264662988605082016060224,411053227052551430178739011,2387033729835088219379450680132,149555918768791765516605643636120097605,124297422703840047780916821010744480582,155537931874327154052391113304481338183,2990941722028486155076035449673,24015492193048044501874462109602634,19797969280835568923860868998009675,29856964834787577992600490628911948,1197918894166332399839671324826093882053453,170161873984532899021906637238098858842,85080409565416877166995646704291877723,85080409565427757499354152972433265500,146232849007118906576016459992380609373,85075865711395200756815505926088332126,11107110617132178985172921622281200169293321055,10884048715314325628370259342148831695450280804,2535602256193645803446979040103,26861594155955160847209,3179184782133857213492353766250,36601619005720289907564,37488324114002409984885,37488252056408372056950,461847149182795861154796408,10142403264408420504685349713515389,3070244840157428127491186430846,35420883443539787682691,2505892903733876423708277281668,156867889997223168094216697181403485062,155537363630088990733758688359177917320,5709649635919088655512741982900857830319362954,10385851611655196043942966307623819,37783489987422799664014,299840169314225702336861072,159525534553730553382055997324031300500,2505873560772485989748025463702,309522645611292308568740759,2525681805457057358504417727386,165508034357877941549547489902951273371,1197934844983480790348695737090046016689055,170161711596501837781890175236608496544,2505877187107222980264029983650,155536227815159651672665508485105587108,217630557303512237895979941,217630557303505640826213286,1350361405808022264822533676775349826130861,682521274089744609681354678340092832557003278161810356,302267613909159947168191430,20771693310113064825004123990430666,2387033729982662174168150741985,25680461966938727551971,93547390278501347530148387449322213805225325925372,5709649626614249296138148410433481269199246333,170161711645962618659065777154384598015]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 40229285075543328156274437680334284338706092663143277861055193859557504782868083840957575266861423384178715111038510747395009724847278269572747622849218785455158051840012927852314952599223956615491207847294747157305217608147569619081266828018533768737155745634635708804248818863336541760626632076130304555728720756411861774003044718824053534556920674396938798033952036959110312935573199194996279868177787939330636271354585684477152293339852916967582206108166552335921662081640068029854060583910047432052205739985232508365729003028326897522268911274193221477439866976362805817377711153561544220751158963372448154216513152198307559778951168318898286580603289701498682054970916072451547525991924760614459338233587618609470357752478065531922389267511931088530008373310781542262702089636965360909705668053249021163021215498107334952141762931788152073647885898022794685730728106612678831193122893423086484196348687851667986029446390227963917052546516379360857690056027215443664882481479634351525910946963692546262876176872550084544937200571120564894188308311222874931261347622445941128661092909373138723122765952314022966487403139570149435592341439935706955346376753872211518452315148457314789456885801591894843966813040059181730515363577553955906679920969610015305188616007483399875513860899031727775005992640443299460145003324167163210845648867287085171789266505977206645024523443879313098189249623919364654801462760480139938931252290555837659351821682480368218864982651052182587452257394513710274249655309752405510737761744434578609176278138102554299057044129875997555087747764970310549788289065547814885356212354125484149500003006885512922811398505566710516133317479747891309016242266753341397452929097258086495107992588138001088749046542677001740430143364858896458981583564417445769695188658127373919128927243122084002660786909379919632518327197609472249911739367646768525200232466064526343593599582255383065439818832280323966102699643661954575487527254322977228132492808216443310752029683070602054331988012078052602112387383074782036850050379320288124714633498982477038725053375753441000179304003693585671128295593815409882461572198567207694188923809681375636246685263583323099960522495783324491965284364455955258478640716982544032749350040359665400303476932765319547940164688734325014828317430978933672234097978136127920858019003627960384721024359211614607056434949205960923668674323079542588258924845845616045886807722263503340756693617089619604088894681651804359795545555588003403613827738875366996001854406874670124079410681493399464536579692647313542357159339638051954418008357976075524636791511423473519082505276953393843390779102881322620284387640362715656050308502543501661427826435008469384145666516148616640521567495311667491621160988885802441775335568342848775669688463264575674106663429315168362466018568090433948057078355817925551283832775592281119407052929513690203302200202558726851451377098850326889476999704057787530824160123188206182229730613890948959980881730898877246498510409442142758707720466094234119384863905051984603927043614050439499156754335991659455362707265158548828347843879196316862521586008389153064660515692470821986269601546731875691086862019579667193844196896247087926157915056920654612123388701331846056763591171800677966462728197197447104861268069230782919488338241229556656481469274096335052256934870075189840295013235624082980426482386844150670259913309498783982360684840348427358500428460816716495819577053561866473468335025585508911908603038389863512462610889628048404200543598963261540649149877021881734321620835777416703189375980318464595159266735090862258293108204237302270253183275917035625538479771173897440665518299575885574931212678091275878461391470114048729016366157700194957722898164069025736061713348277597474631901697856422715436961358)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [270825949751560991858005262,35420883269812655265040,93547390011719972026451331254504124695890420340108,2941500285440398139889424536973,696967412583903371714232239643079863735696,291385954105731089848112546,170161387157173929478655269966676891044,1274166735155674272595133130038199681947045,25962752021863695240961919449339304,1257898212318245725861173302698,170161873994436420517592073447528207788,309521760167611957567559086,302264220266753909519619503,2179031998088632935745080137136,1862070986719092325310701671857,475123490992455653476341170,93547390011719972026451331252141284101203275584947,2228539928253725423486414689717,85075865770817532749033080858889459127,2179001770811017847712174937528,2347411190672137388043544434105,291384329783294536016401852,2179001772729515266772325406141,31073919280669985137337926851466686,1862055270388235384555915580863,2693850619857224027070871639489,180783526801411191106866257673824179650,25962752060549764298607201159255491,3070244840157428127488770414021,83315585216033277548993429352652483041401502700998,217627899927345770741667271,29856974723800339592247008747099593,29856974723799454220641849069540811,1328619227943643245838070093899788701013454,24015403058946036131662312263226831,3783299521305122741461758973393,85080896402679366139698865363563615698,2466271568626570575566047319507,473917517606792294112368084,11419337386788614432134642862816273566355035610,19797969284462789789188843414656475,117291216078102665422525656852680589960493959255516,980081013688912721784581051770444043130334,3971529260349488618924362831327,4011143341606620787721134806496,4040853910519472292437958464993,3922011666748075786047642539490,3892301105805226659450063558116,4050757422863752956517906781669,33102675257948502351716419676804582,980083674092193914413082402358827340207591,8028823664138193783282380535649761673179600361,1236238934177135814902254091255532728236478049877693930,388084079742191779422967275,56377825827973983311340,35130401201400319330213766554752493,25151386313074542980998493984036334,8028823669456971748105579980835895673098540528,24015492194255642137883793501066737,8028823679426749931015216438061133184681252338,25962752096824622490822376517244404,345601251433146965158754465492808087891516762136754227281976863902592359994879]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4245722013639456591941985839653924645239087845017581286410538679349269411176601390485968082786726442359557706620811155353091046553530853319654274651959673910108520632797147202738840890028860857173375419196075821137212480160163089718441051421881174319375658914288369632214183319589027445860371733020476596355510716063448613136156597831772279165771243621598445779924733819412434274775784359782744490522435952094727901681761073379415388578608338006995860345329953136581216187310114245470035807132085260258003675221805946775502192650128230238690441133077990352529818874054433026608010294145416641517169811025390985993979324995746623863062011400866088620827478045928135435828035565889712001394951587996663772469036503577834486869224948063258013915519457122762242561084260462517057318072927884505593618201187499404044166929668071869564183105754408915475333294729869704302638805727766582284139627867149994343298778303151170058009874801662585897706495607205212268270573158704316479325965672978674936224968232771955528310915413179332770771663162757949065043301672664749502231006812813657128782654878451343409882003159874570518126067032431416536467547102490809293628604656673505701925867118786274929082902937363967927024270807636349043077457683043334392854397839652521838920039532489926775468216699134602510312784348676374944045667107123855633314752720902098563812857428932273226667948022534258466267134618534846765582490374807633817379103555986145982019746924992905735682154684839789992422635400353887266525637677531985841892212515495157370119342915736516427428310162747452094485133038607851722702425927332141783645741003463860789558464737718657031559636957522738599122213821419218716081942227616343192711449537135703193369057185252756904053681629678445860891423068266889325754786990675361919010210877270519521334039389434139651068874925648453049774554398987191428620835851215189814821863423608722241997650291187808662818216034314098838762256158034826512011762580055786680394888976716290808900131916825454173379423393999086973224856467584760997511409323151299226280471726874893521240097314460841757032673814344275288101865927874820865139333299197528330879460705668823755934709903488845706002376215597785235685911330076038183678711121714258538335882053350606433001002385541717412987826428336618893744245232299052986124577318880848993996137481409706385001840046423532355126740930872087152624956458152226654362407576452651112422300147363552233272416347499929422959382109867061709292074387965534427870524942028056400074786348948199443915767349521400600925440523174085184130611703083616790756018133214267078362840486810959443955934143984330958933699697675846634089541567539936759716495967979501717488379902548353932258995233630779789252550729933869932624257904690322906493297498238622640106099395968219551193681601187767065014882868424773861928039455580823124331597951948323818297064207080169924652116653892566694162741220404584600443520245699451196555613388573110182541486473636226266629947571046496083818999140674369639745460181065011369817907753498573821600474555617417656064942708816501179347679283260459934404148122483445745)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3783414369405650210784450156038,217632180869227491599455753,3070215825937757376390993778188,1017738592854262504650307114428086551234803611275040271,309522645611279106643564048,2525669716493504679048043238930,156867484299484477055626486165603489304,302264663042668083249223193,169491742487804340441431486725594158644,102317246523476110492938757676778194543122105964186,65772123456620083472649261347157403913348205188766,3525793483219698919139366246048,1274142143788507153482184021761756233340583,226094661426368320423237289,51427902905619437618491138144690539134832464020149171551246117,33650104057087244506919,11419337386788614382562639038916318334883075882,2337507670653596726175056697131,1393958760278249887178221021078019966637869,7258713113343789670027807018659967804566480275795540711229,28272734626135314694450491989999504471947211833276049228256012764842334166,1285030514916167478086221430353706018805720,5709344705696048904744556471907288261566437338,127330170204334846743036789695678710053657002239665768838061809101110958359791445162104816,6275223859001508832259043408965893487089287976295756807624743833654976136562519307647254911031295]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4193923756295593831159130656284486791898273928352299647921266123456296418756644934086336315577212084375854036950959117109576034858611008197528903425139117760394073926852708298856354368321071430007518889017487785181795719751233481194838002421650057048129471538336858733322209461845160370809436689449497199702815919570149034540232841655928818569967421433342182232668541159745316379997076177341339823795758325726546683450978567792280894600562002257896809475811016581453005809127092702552433090077749446377446451400905973114236111115127535990692985111124223009841292456622620767609647549662798426128609258672402278707774395001828818231912275589770768267104497091980540221501378059830142419681480154329897037974729681686417257240464588522194157379776728700356681779905606498632243778101456136666073083092706749447500406403601131626123643102708634485858555752255443514074955522656048965493304532514118952042376474280435793415780520489807057222276183687584557852415714994858813407705624417578480618408623423701689970491270754270827126666253213533866115049830397250439586624013876717254100590744313932248393138509436660695640304863368078806255245241275622428008018330927160592515114064166103822820543364173546679660268055670637410342666859825105010449753656908946298335040336962959828254574107051051082917935558005303933063965876091544920426544878277124039870523250853230561394507510541499782079841471461842911826391845828837303440263261757880675622748593166050808845942003649041299949986439713101848569876332363583592161764596495481706725911480815415279625876674599372002795382501522945626800057928500348110714201404727223740498333508993235968880134129360002019881805352444346327741935488511372618232950326830902819959957878411579779668537753337276839692868421425274365351182337178585291523972078211408870322904951935242115261176214701002472825377787447870811330765719012218443747913517979546168542552776243214320307549931574977695212178686922425824753477399215639870303999705471424240101829762062365381468314030168571484973358804224993143582280771806381097946637286589814110514357285371002519346439440270335186160276534542508284165918224027712734674071318204557083906957786061884817188817115060805214829407661273408177757607742781675744774994650283106078859790877818314025953685816158799229888412857387366989020940713746006954046367981488980487845535696777154892707636038768549714752649128743860622442393668865097204021706700441986270196442827516260930408273755784854692044288490997078724849573344747283385835036895549648912780415809463530277518395247265802680276446568759855399196796916915030327572926663193973863299777889484239865846306840293973434712373655101840901612312055971046205518085994001294403622703689842924834236328088363590635760115612992527124514334526296862035613018286960926243712493073395269550125933791555692393746960860286249882611081598121508156350099982585306507319171982960529332642813987057)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771653705709708188312410881923128,301054999191141112865396793,19148862829526913703079404778428474,146230252561567102559167579234263242811,3070237587045214272090736465980,12489898257260267394153936120323303738756765761,2466261898843615301426419996739,871576285513700948363704834117,18421809480117203064462933355280439069611104475,220051065219660176806254915,421296576054920475102223325657904268674800939208763528595018914116,307093723817714255209830735,2347397886880185222362035788112,29856974723800044444341829394274641,299840464966534039955183954,18986355933257771953674485075941730,421300191665520057830343295072612036290656614165499539878898342340,2377097571032865145967030704590,421298986461986863587636638601042780418704722513254202784271866330,1393966071681293523295602403635765437929950,1889941313295707498550620453923167857159653359477313145224143868161115768641231359]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 448281181372739278457772579179018754726046223986624987373417536079264180327960914932829234166493341146189058944917539287230605591713135925215864226099732018800330656139979968994554773212737360207519346845720596288055240279839819501870871759791225012134980581011170960542085963108684926054520621063188305610600614511550083819181511916398702268811640820195560219689384784808120088389765168859497845250010361566211950700257794243566168805506865431922874796809025783950275204942599254816275744049865558702933166073313578628232629010373008030451612225281284387442539402144480292842434749217543015071968196213126036398775570399169516554579336578508189628066718600786648724577411586098213826699812051007060494512345524905765682258108024015919197062542571953117851512902847306037133378545784580509907475273632942254964981717368955286246443461881015478593743457531778708046222937583412668506739853059713931929110090317171347571173250942737045464130969067650320312149050798282497937724814981993059397573787649145993767385093597758143936313208200351643271493749406227651594543893129639662567872091350514180802169726587049239714076976742057404718252797283664694448784576056714827881887459434266769589429533565597161761841964469047972825347142290809578454555501549615091134049182416412357502596604392087383073866170348650957642343750751081239245636708378417616562063368934225431985639976993895439219935470541979011908434045436550762866419677869852772827901032345069854547143656845611030608695860374833766199350242663399709001827201940427428937427717873048618607083270078235520406585582775695950733820736146818647212009822055963192961466910897685365887686821247652175528019158134381160661414984366309462682094835998030941571786266763482060545480859439073548985896777833326886827515187433376330669125577345716175830667816276247917483891159484601007737724170813142860264942166901816897926959235656725830995783626744720461880867561900145283365971517411658376320395445240398912914868026474692463713351114998915894796420969316815831026825408208659293522403073111986449731281692192068247653671626125346820726524587214889917400048569065940575873013792271380664448882620638720481700186841046483638295702222401804975189404669149227733705940005615797482794852397639846768197916250489493549272321487603746763118145888306860770818307197869746365587973292402329517440958403611016827636167523081998568047415279119439972416075530651164093617717721229805506204940030009194528199503434764975640018060949209737111720229200741695085435472048609522111483198253309673837277301689976096141226664287282818767464892350872645701974966220767605144058364503015219965064028539104056327966248503821790588615837586756937546070299900164395004549419528075149672739323490595827184120379245544731577172882901030643931207934095831139542654610349915263661766611375087699655936392671377225182072279049370289990066986552528)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3179184780067569644867667106319,3783299521305176819833069083156,3783299521305122776650426030618,270830672514492581113633308,31288920815652421900829,2317687330807708997738580023841,19312782939258351699041936298476515270893476392,483583610546481434209098283,22717259503954093588206726867982897,3070159005391055660314035690036,291386101679582481231518261,93547390011719972026451331252141284101203275586102,102819994167,766317930853006038666811870763199996214418525901855288,228514579479236175826655801,286549217377157682893822522,19148456745298000149382382705056315,19148456745298885701237088378559036,19148456745298885701184311820425789,276870578975884460879649344,291386101679582481231518273,284125167181539904188717634,286541985640905477520235076,291386101787668872288410182,286550103253218785179867719,247856359161035764796889672,217629819181512504533981769,226095694660222397296548426,217629819253587690757954123,276870578975950431577315916,155537525879462299632839024518085614157,484805817913755934927231568,489641521192214451626056273,494477224470672968324880978,19311191457601483733368275115317844,149555918768791763598090196957818919509,146230252561557429971856909672344066646,19067327115347350196747260145310296,146230333691189799949548614308486060634,19554471367620743226769858444532317,2347411190672137348433476721246,19148862829526913342747432380144223,217631590501317732180826720,156867484368849014840744787823725779553,2347397886879320513623946041954,18986355933257771773517277655603811,493268299551892628330650215,475134412329739581914749546,4040853913323791790981007415915,14604384811106233513545798992403052,3882397587704823139659402222189,2228558062140731399352670100080,538814737213903804059396021885603044267029768149375625,2941634485504453225565656717964,28272572912530443879023681240288509800638524409712819757750117206938917520,2466261898843615301418098498211,3644649025913053013596536543910,3763492480381408760679576804007,10385237513598046985390305850464936,85080409416816924345767013384495045290,22716853402798004572322498997689004,10385237513598046967382504410749614,3070159005391055660314035788463,65770160871263219621701896650241146402462988016325,170161387157173929478673328357999516360,2109667457499627529466780719817,361495384313063759107201741,36750364191114240072399,34536232493508411923157,1862087911828140880508190333654,110354525014776092593427474556013909635699277798105,2317690958323325834957080369887,2268123782970968127793142307556,20203726411631174452468222910929639,301056917940763957074205417,301056475002658631892736746,13827442119392448431991800924550294705718729453,170161387176995478250344712988931005169,170161387176995479578258060527630162681,304675872178458608581352187,5274020775876254605336801121704700,299840168900026480161594111,291386101679666078475229953,24015492190628864679039905976949517,282921849910733841001749263,16633358636812131739032441488808720,119639120352775222838535430268986202897,301053966119418794485783314,33507709397909322960942432741169939,1246920884312142295014295442080674407127845,119640743064411150613590887276882828071,217630557339549835571370793,156864157726817948682332445487777848106,156867484041992947408599944851371727661,22717259485820205879642928583973681,217629966953473944232958771,26861594224124881771318,10036359032995901300434053799836433991641471805,421299188530832643557767933808787880961361543429832051623661444009,11419364609377075542526579774432926898887203760,20771653705711036353817548248718261,11419337386787721629726326435976236700993362888,51427927392623382586922290936950203155083411120147242830568394,38483090865249542329416276866215948633093486819924641747654127560981170269311467474051698851151209212128671505407]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 60822942625452688131923334651142724847375951856555033875585344852164793873336719235906879720751070975290986193851452109147739624950716761426810464062945777956386294006945284547072846664637292539393810017683882502872765238624291740016214047757665930851320633729434414218934402444300024953884957843068543165816837502091923745012100941310451837856172559886594893316084291045685508708654451664383256849168162998099802717824189681050796700320134263079562884007618624069542084252507158976689027924857710019320959176215089512045135985015158501418478435685432366839384202075020727272582702063921975191543536256105213782794732160348073802148868081199956491502446414562621805013840964164056093851784976779656950581356264018989293504554752187102377166803737954960389366692511607969608299556174283519270205440551362662378965763049557953607253442112710313526371028655682260949886239047841677179868428585544407762038925849061703664602572384003093520104927166999267715053970963209786747278175469993933914982027492717071305012785671185628703312244287471671596845672133821815585472910440409524897344381340338584031220486764083006650939665158849561430357980281551258408172915436676611959923312610113054348181441941302644599578705691878100669665030220497564802636826971674739931189571509666878954382215247768393575452009700718746945264693228907909399526821252753256373659570378880997618313576018578137661597180862352015167280187102874001233016641299392065985473334080908747508994386931399674672482648683988205888744490117351175519780646081515774571855608363995758542952954972078463802714386905976473518027996441795808515443938927126377445791537020147782503081502725454864907916641264706110090127651054657286812512209750754758161389796666537803385938439632123535114098933288222332522835554829508297041198831943601436325491898668077329915748610639263920098966862210660065867534546840847540693201212280419561857340545320316067543708337565048615170204059464854843857394153318819732989611699031316057187974675889208723069027593547935500240214490082885270912561220495822407758363313448639174093939850758595645185416531347462696835069500169044592777559487942866762451439833045267538659460116440879518932517749454844143717450717178420203449557186981380167434547474642591631403621466582801555961330652657959471013207310106726974843938456497037854651024585296087779247509910713623798809461593829171415628509940599858614170174028297365418456915913054319639090151171367161636858261513437291520959576728115569701264407698008147289371039713214467832710583613256162041460654615196478517163934653065249869495250021462232808620100590077919967739473421616873187975596017148765827125271110047782918335363799244985852752256144765091408132153319336379276165490961051549837456780057350135102086884661087680626046189183628555789438010283592149920560972278598485418268107932426227496948700296233010667492616300511327808709779605060323111390673282313305248424846257970239847048264419501889549863813214325815850665688216562419936626480962446671409824916397809498538202053694492951982533565361902111511276158494885564464658064469377546982421440540111564633900856252405860239610549146562194854308349624908610366956381089141488988270709307106430912792672764307318571267628897481146216753366221473852323850849654707306646601920067646531915358972916301427584495955028766282784487528269820898382684038024870522689574733771943948619158659173150565613196469734726337579570646010743465522811011880520630976499915285828055512534411119804)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [20203597646518371782186075667700820,119640661944673837879041021287901830231,257527765808060001152539736,2070082396070390630339648822362,232139881090491989483887707,2218641246004030146832122911836,275661652219459536560626788,2367224278143410836620699114601,33751048800381666482534586594237549,1355841817297387687452925180839968745331831,2931567749578026538715784060028,1355841816566824733197240593990297393568895,149555999908333698076279027384389606528,86237161112368512269348181091202941153329890598019,301056327464807408079772808,1197918228984278472375409085872618018839689,83680782252110738784141767995462434407293396589710,14604384808688381694157157015264401,766317930853006038666811850939234406173729319069981846,421294165647854086616810012706790226647416199472644087424428055703,6277772272346229651820808838369314458937497289400557542552,6277676489547825468758522682983339938203737961613969366169,3070218249840036750417498545306,252694571611026085157411995,461828407236815551720823964,251479742346921315980713117,4090296557361977900505666100383,1225140818338082313350894912270920731466912,33832327020623619678736363153398946,37044431188388063354020,36750364147119279447205,272041222350268193736105127,20771663611648759500179230644903080,6277676491009550124434435712129271310868392242412053109929,35340392484715523519181627931612759684844667968193447471553941627487952044,6277676489547825468758522682121731253009528121814349552813,51426725802375786240069817813726094276816029937294907976424622,51426725802375786240069817811941172903425262633868709518351535,51426725802375786240069817811941172903425262633868708981349552,6277676489547825468758522682735751931084639773566575090865,51426725802375786240069817816971596770782085435848002635078834,6277676489547825468758522682438646320918170640658354707635,51426725802375786240069817811941172899797747305261871464422582,6277676489547825468758522682121725207494788150554603855031,51426725802375786240069817814537687806467553140431417395944633,51426725802375786240069817814537687801631849861972900697119931,51426725802375786240069817814375131384132440524881661010615484,273225232685791978687696226248922180190143569957817589765166928151926624787647,318456517544118617525028642267943704388698572500268298834252593156480867802304,3774813821138862633694260764130279003087513788530862919144178922953921,258751221531127454259749853122838957196898729645138993792466035773100905766082,345595288459114600827428091879354932868048592806133520082838474213396925684931,4179213021146122230614265990435570140122081493788657932443867896126661,4179213021146122230614265990435592736998009837358497297163892661984455,30039851290380370530431735429383922469594155252330522503269129576641862856,3209061982327666871840826623744009919559477123043209441416654896726951511121239243,3451189147836927515677916754389347026774170845262098691396528077839568,273225232685791978687696226248924187295327715593848128871530385708457038224593,4314012754481875429587601065870698201120211993007757475852289177066707,30923274822769562695223384179755120364729425776046006950830724183858126036,766317930853006038666811850844937897095883064090074325,3451189147836927515677916754046337748457610442908418894690184736578774,149555999908333698076170940993332714711,19229893401306305956116057136962798,766317930853006038666811850912638038142207477226446273,5675490061172982739218285327765162965578932470319973279061983445523906,6277856080696120755117750310472439113756557547575266549190,5823769767842311258088953910743796856014974022763444475376084338908619,766317930853006038666811850901757705765675814654090706,3451241810410759191548776859923648714660314356018927734766872057126399]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 11305772048928393905007720491398670679908721537330902467051182510307454520919016756695997288621759278376165319679095787593897316451156988465577038375107464655505500276863321030014803892170399460139595959194142368281528064184445392275879973587653403241627751019528724147590886567141457663560043824710739938307605669194640805949016441479961928580981300498369834383838475135130989399208778688000979530750504565945705758955174211892601292418762068039783312886010971701656229362011126135296623230343183104081580175860331204942299515042131215429223541502422429791212426724165232689946559371653181510476799272616392907514420939682653982461047633916797537818228328045401734420777614481118308344207718807360309517548329926203567754306068141093158656993104515422208338635301045582859967133010280717539216328150536756314007525415984009184254021816913604988810851189365045824666524489864506261520268259349137021968842836191508458302735486071502521355540007644024263651406180118960018742357661345591527256054265681536563427464791260600157605073924066485150853586020029581740538182096058150210551984677300853182564198905912723018167808698792891713800768186452730658050035716625435090655907735211869437112529423349216420371800065501301444819038159961330083750097656160725971227334049361399456774845566518251057453872435383989015441193518390306215895692641233171477061178149572900816009577359212706072115298267775467705394570253302242039302025432649497945186498955318251555939613919202052548795394493138424994915198921964215575114759627214113188363747062520918006535828798372885810212789458144568299839277731466758121472774857705819029343710244993244041504457849957064554462736556565214226862353341624333352457358616498474305670439317881963071752278644265259444176486741338691420422438506907383110835876103496478733936446837414788064574406700654701658110971619486201650418669623395615178722973929489303094074790287276442075952250462896362418609803387410799875989521470318264585255973314211193567105021428146489934459672491394899661166124194655949572204045186776615918561381369805188395297644096028295941251748768971358036677268714186634222388001042838549213338809025007169765263860199160152511779544901288779540765464839158407372282890825748183649002504292514948025925223537946465558105595509013203990890315848654068404801219289882692250368706539487840110973141443226352554133632691498045905534906224252636187558105937022252352515432736277704650886915389785375957886359213096963786915833572121455587646481230899453947585912038182926852615629341865591693434737166773658355028865395184365214082294884995001647858715093007251669834819936206215817806507682588676449019537374735213031230987895137658688061001127077154814741770157107947605089862400800074968226034547054326690567772520310989776435899155885389531243099104780139944675348093143926256783669544540869747352234540681104456875170349204206475074882538028283142882216475595666017368080839754512481625207055866870176216758161884961740620906816912347183290334691425719988168528142600570173118472329458031299160889174614185724691596437509866144936289093846011252044317111902534406651327594895050425570680708313630055654050949404469219342286753845277046313779693430639049381273844141843304226045958803072378663314918432)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6277757306569463383374926432636661295155450994379992637098,6277775275366941992169484392239303388037063022760915410608,5567650274504380180039617267417090426195484377011215533760484356693736,766327796212092698165884574296463311059494142169358082,1187029193242867856621247348783286718963485,2179031998088578883751311187817,682505193825127095997055944582837715787615105190993784,51427804694204159558376870806550953828092656029231718851714985,51427804694204159558376870806550636906979675458660382903148522,28272586346428645365931620590264233893926716279688822601613273764860305406,2535602256193645796848029966335]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 39517859442470887922853350612083872350184380351254171132594253693492369617077186111270003053216190866161772790418407643082875790875970558623863394442550686673837416938188163720048685387026847078053513222454278468334960366126951716795372571999857775254523353316752182687552283264404070324303473227503171341276704000363147377018672236860393843045202504161587527603837768967844908275331892286955348950665590753131665991009087735011785454620413412263657403814334153792153366497650480496012054136347602360899325638610074821607202539668093299135108311936151495423011728357406708683012479798472410236605495730543343800233688436771081406853482447454939343957855828751716244005305431000711891085789039933037073212668162208105141623015580812320892682306088130059622440000496027646970033114863290585117641565054304736570302293297322383724293110501730617718836356370281462533725994951495065198446677450290236615221284643356428831328814559717433328763933304194996322154781669262182930184406827178156692331980739189465272535831052085319453179221466166165031127317518406427218703206942344043477966095672798577316669175805764800773600534173960684926355010747252212505250314255488652875077879539863630055505567226794476029277004154528789676100652632210016384180731399284866158205969343735452668581130715280754691663118845557268540591920946993179025892881690102960922018165652613825826648253964200159844078672487397448063965071063873443332530838806848027305782806883980980060820250417344025654455848274216427838685211153434484762903797345271337483256936728900565175975592649298494005700024058169942004704650123224013455977381937959394130339499624481319497347174607095018160230577213854080595844098309430951483751980503258867532807533856534139244302874662305455474312785634891224039163722332106944654451533494300299542589645862105539905138507555039913515403605340568353857597973274613004796742629762285692506234927131565495040754837399917463919630990722786206326848447263132511211457173201480508522474034596443450886938084007030783250931560396528407394471618159461982477229401125219482665838052085117997093942531522609112174464452202861285301362367264671747756730276556886419315630501552206564141803342364513686783258088020448092960712457970475174903027222961896737651619176375328659029876228504674532813022174029136598188324409083829575423666803266449589302333629013933084106698991965124047376436936478480564060019798515136031507028094480152119396200657173957411955161611916665418031742807027941344993049203246376952230592707022587730217684487232090516219079337077216727354379638753216897264111957133686828415519931262110453009706931276216407313971041550278972710059281582557465190947306792337505073162284270409465762215356161620617741927160434758761506145180986556609775824622103494235759735396)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93544669293579838704444806011344868056398453580043]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 268 s8 8192 (Replay.Compact.unpack 268 8192 908732255516739945545700179195712245351500795314323799033558755232670951458275393694991223454002792003030894647736561078609279361839889403002954559121163476317823146332684219928001726392765959063487737394536314731258840377580238961424962541586464050829994396060548409398882504306723126153798918447940296076781298447774344788721066333013808923783938754601330559705506114813623803793339926743130781726746656821461883709014484428050486052059806508546568862562015390436957014539594745047404057315342505756043237015045325769178826957433881293655137307819437582674676841122857066800122582373159359178569579977373298105523815268151238424940549248925407548886500215936680811916137088206330941904846916156088567345291554802478031617441592524180607444928598693394491391174846793765908423268722214379778017910678025848234172199133792013042754925016183567902224526564851544230746715329656387195201646045076220125063050692518916689353688033354009488776370328485607742995284448952246833426490404198972381971757254331124035385405072663764795291665525281652678020441687410799207959222530632978707165936230134270843411268233886791053813682486449685625106045819521456903945225425502354180524857320035927554322424954862082856691096904333349868147619833052084978366749408159329251155566691038890997482905991699970481588138433842472696760303039667972821445401638496783800590611495786842654220201224427148336249469238091276018674960067644)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430051932596435265569447208957406981404688947417797766414336 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8459
  rw [show get s9 8459 = 115792089237316195430051932596435265569447208957406981404688947417797766414336 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have bit10 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430051932596435265569447208957406981404688947417797766414336 : Nat).testBit i → i=41 ∨ i=44 ∨ i=52 ∨ i=58 ∨ i=65 ∨ i=157 ∨ i=174 ∨ i=180 ∨ i=182 ∨ i=187 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430051932596435265569447208957406981404688947417797766414336 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430051932596435265569447208957406981404688947417797766414336 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430051932596435265569447208957406981404688947417797766414336 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=52 ∨ i.val=58 ∨ i.val=65 ∨ i.val=157 ∨ i.val=174 ∨ i.val=180 ∨ i.val=182 ∨ i.val=187 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
