import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 84122371432581)))) (.fork (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261243017) (.fork (leaf 7379454313395251101828) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (.fork (leaf 42334217805837) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 7526974222789667537028)) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150)) (.fork (leaf 7600842271574514024582) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 88520417992845)) (.fork (leaf 114908697059469) (leaf 114908697043081))) (.fork (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 1204243)) (.fork (leaf 12645793161219) (leaf 14844816416771))) (.fork (.fork (leaf 28038955950083) (leaf 85222151577731)) (.fork (leaf 116008477155459) (.fork (leaf 85222285795459) (leaf 98416693764227)))))) (.fork (.fork (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29139004465171))) (.fork (.fork (leaf 46731190509587) (leaf 46732801122323)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 7822230220957683957892)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 118207768879251))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 101715631349911))) (.fork (.fork (leaf 119307280507017) (leaf 119309428007063)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))))) (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (.fork (leaf 50029859676187) (leaf 120407194820755)) (.fork (leaf 6862900449933387776138) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))))) (.fork (.fork (.fork (leaf 51129237069845) (leaf 18143888187405)) (.fork (leaf 51129505521685) (leaf 51129505521677))) (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 86440483642843358226989070)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 105014166282395) (leaf 122608365609119))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843072142)))) (.fork (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 35736342749213) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 35736342732817)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293649) (leaf 88521357598865)))))) (.fork (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 8265006124671624773776))) (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (.fork (leaf 91820295217283) (leaf 94019318472835))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 94019452690563)) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528357404707)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589)))) (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211))) (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56628003282983))) (.fork (.fork (leaf 100616656707747) (leaf 100617059377319)) (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1384489) (leaf 57727649128485)) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308)))) (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 97318121824393)) (.fork (leaf 128104984289447) (.fork (leaf 128105521160359) (leaf 128104447402121)))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 58827026571307) (leaf 90067113590792198824411146))))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (leaf 129204361715875))) (.fork (.fork (leaf 6862972516324592599178) (leaf 8633913991695816810634)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307602444) (leaf 130304007577771))) (.fork (.fork (leaf 130303739125925) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))) (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 131403519221927)) (.fork (leaf 131404458762415) (.fork (leaf 131403384971431) (leaf 131403384938639)))))) (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (.fork (leaf 35737416622121) (leaf 35737416622097))))) (.fork (.fork (.fork (leaf 62126769446959) (leaf 62125695688721)) (.fork (leaf 35737416605737) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 35737416572945) (leaf 62126769446953)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526761)) (.fork (leaf 97318524526737) (leaf 132503030849709))) (.fork (.fork (leaf 97318524493969) (leaf 132503030849705)) (.fork (leaf 132503030849681) (leaf 97318390276241)))) (.fork (.fork (.fork (leaf 132503030833321) (leaf 132503030833297)) (.fork (leaf 132503030800529) (leaf 7084346957107568115856))) (.fork (.fork (leaf 8855301943827497320592) (leaf 1466419)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))))) (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))) (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)) (.fork (leaf 9002857885867424645268) (.fork (leaf 1499191) (leaf 105015777091763)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107957927) (leaf 101717107957911)) (.fork (leaf 105015777091751) (leaf 105015642841255))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265)))))) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901))))) (.fork (.fork (.fork (leaf 33538661785629) (leaf 68723570810925)) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216607263)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 35738356260913)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928))) (.fork (.fork (leaf 1613893) (leaf 55531042086981)) (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 125907840344261)))))) (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 8412634141899923931268) (leaf 70)) (.fork (leaf 198) (leaf 4899528711))) (.fork (.fork (leaf 6912925767) (leaf 5839052807)) (.fork (leaf 6912794631) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (.fork (leaf 40136939708425) (leaf 48933703852103)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 48933166964745) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 51132727140427)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59928820162635) (leaf 59928551710789)) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (leaf 114912724082829)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 44535523139655))) (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777)))))) (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553901350691461298487368)) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132505178579089) (leaf 132506252353737))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360))) (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 51133264076869) (leaf 51133264076821))) (.fork (.fork (leaf 48933972254741) (leaf 51132995510293)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 119311441748167) (leaf 122610110881991)) (.fork (leaf 135804250415303) (leaf 119311441649815))) (.fork (.fork (leaf 122609976533143) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 66526963769431))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526963769417) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903762043033) (leaf 123709622493385)) (.fork (leaf 123709622493337) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 67626341195851)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245066955)))))) (.fork (.fork (.fork (.fork (leaf 138003676356811) (leaf 122610245001371)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 68725987057693)) (.fork (leaf 68725718556749) (leaf 68725718556701))) (.fork (.fork (leaf 68725718491165) (leaf 123709890978005)) (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 139103322218709)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811278492))) (.fork (.fork (leaf 9298154428528259072156) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 53332690034719)))) (.fork (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)) (.fork (leaf 140202833862875) (.fork (leaf 140202833862871) (leaf 123710025162911)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051153) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212113) (leaf 123710025212065))) (.fork (.fork (leaf 123710025113761) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))) (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))) (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606166782115)))))) (.fork (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 59930430971941))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596)))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)) (.fork (leaf 128108474179749) (leaf 9003074085041039229124))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341)))))) (.fork (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 66527500509225) (leaf 108807456308923179341512744))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))) (.fork (.fork (leaf 132506789404841) (leaf 136904835915945)) (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063176)))) (.fork (.fork (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048)) (.fork (leaf 9150634525732254580904) (leaf 9150666052579047833768))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (.fork (leaf 67627280851019) (leaf 109412288176133265261609002)))))) (.fork (.fork (.fork (.fork (leaf 131407546245323) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68727060930667) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 139104396091627)))) (.fork (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 9298240007368016167116)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 132507192090855) (leaf 140203907735787)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 140203773485287) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 8855513644349823500462)))) (.fork (.fork (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646)) (.fork (leaf 9372022478413690945710) (leaf 1974385))) (.fork (.fork (leaf 62129856946281) (leaf 62129856946225)) (.fork (leaf 70926084202601) (.fork (leaf 62129856913457) (leaf 70926084202545)))))) (.fork (.fork (.fork (.fork (leaf 62129856716849) (leaf 62129722695761)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507057856721)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))) (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (.fork (leaf 9445818463007429755056) (leaf 114)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679219))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 139104933028083)) (.fork (leaf 136905641320677) (leaf 136905641320661)))) (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 9298276040562678857908) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 2039929)) (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 136905641238745))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560)))) (.fork (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (leaf 69827377979507))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))))) (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 2072701) (leaf 68727732019293)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (leaf 140204578824383)))) (.fork (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))) (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089889) (leaf 70926621089857)) (.fork (leaf 70926620958785) (.fork (leaf 70926084087873) (leaf 3162371)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))) (.fork (.fork (leaf 3457297) (leaf 3211543)) (.fork (leaf 3326231) (.fork (leaf 3391773) (leaf 3440925)))))) (.fork (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3178789))) (.fork (.fork (leaf 3227941) (leaf 3408169)) (.fork (leaf 3424553) (.fork (leaf 3457321) (leaf 3244331))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (leaf 3359023))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567)))) (.fork (.fork (.fork (leaf 3195205) (leaf 3342661)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3260743)) (.fork (leaf 3342663) (.fork (leaf 3162443) (leaf 3195211)))))) (.fork (.fork (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3293515) (leaf 3342667))) (.fork (.fork (leaf 3211601) (leaf 3244369)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))))) (.fork (.fork (.fork (leaf 3539285) (leaf 3539287)) (.fork (leaf 3178841) (leaf 3227993))) (.fork (.fork (leaf 3277145) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342687) (leaf 3408225)) (.fork (leaf 3440993) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3457381)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3178857)) (.fork (leaf 3391851) (leaf 3457387))) (.fork (.fork (leaf 3178861) (leaf 3309933)) (.fork (leaf 3211631) (.fork (leaf 3244399) (leaf 3285391)))))) (.fork (.fork (.fork (.fork (leaf 3309935) (leaf 3342703)) (.fork (leaf 3408241) (leaf 3441009))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3473785) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (.fork (leaf 3375485) (leaf 3391869)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 90119))) (.fork (.fork (leaf 9664782352) (leaf 10604306462)) (.fork (leaf 11274616839) (.fork (leaf 11275395112) (leaf 11543085063)))))) (.fork (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12080701492) (leaf 12482723847))) (.fork (.fork (leaf 12483354682) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 16107044871) (leaf 16107233392))))) (.fork (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 16912449543) (leaf 16912539772))) (.fork (.fork (leaf 17046683655) (leaf 17046757502)) (.fork (leaf 9664815120) (.fork (leaf 11274616843) (leaf 11275427880)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12482723851))) (.fork (.fork (leaf 12483387450) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780)))) (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16644137080) (leaf 16912572540))) (.fork (.fork (leaf 17046790270) (leaf 86871082516496)) (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256)))))) (.fork (.fork (.fork (.fork (leaf 102264245534736) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 139647641436176)) (.fork (leaf 92369580261406) (.fork (leaf 94568603549726) (leaf 95668115193886))))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 102265185058846)) (.fork (leaf 123155906297886) (leaf 125354929586206))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 102265856147496)) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967589650476))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 138550008840236) (leaf 98967723868206)) (.fork (leaf 102266258800686) (leaf 11677589550))) (.fork (.fork (leaf 116559910174766) (leaf 123156980039726)) (.fork (leaf 125356003328046) (.fork (leaf 131953073193006) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 102266661453876) (leaf 116560312827956))) (.fork (.fork (leaf 123157382692916) (leaf 125356405981236)) (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12482895930) (leaf 13893058618)) (.fork (leaf 116560715481146) (leaf 123157785346106))) (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 136351925076026) (leaf 138550948364346)))) (.fork (.fork (.fork (leaf 139650460008506) (leaf 15301640271)) (.fork (leaf 16107044943) (leaf 16643981391))) (.fork (.fork (leaf 16912449615) (leaf 17046683727)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 5, 39] (by decide)),(m.upC 7 1 [5, 3, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.sepC 8 (by decide))⟩,⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 40] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 43] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.upC 13 0 [15, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [15, 9, 45] (by decide)),(m.upC 13 0 [15, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩,⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [17, 23, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 51] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 21 0 [17, 5, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 24, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 26 1 [27, 24, 18] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [30, 29, 23] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩,⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [46, 36, 60] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 39] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 53, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [53, 60, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 63] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [54, 63, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩,⟨(m.upC 59 0 [58, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [60, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 47, 31] (by decide)),⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩,⟨⟨(m.bitC 17 2 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 3 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 5 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 43 2 (by decide))⟩⟩,⟨⟨(m.bitC 43 3 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 46 5 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 2 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.bitC 53 0 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 4 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩,⟨(m.pairC 22 0 49 0 (by decide)),⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 28 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩,⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81366276542477,151735020720142,46182978195471,81369497767952,151738241945617,151742536912914,310099059052563,327691245096980,362875617185813,433244361363478,327692318838807,362876690927640,433245435105305,362878838411290,433247582588955,433251877556252,50583172648991,59379265671200,112155823804449,340888606314530,464033908625443,340889143185444,393666775060517,464035519238182,85771840229415,94567933251624,367281180872745,376077273894954,499222576205867,376077810765868,499223113076781,499224186818606,19596021807,27651706928,23354118193,27649085490,57720213556,62015180853,53959954486,62015639607,57718050872,62013018169,195732667797563,160547220000828,195734815412285,178140479787070,230921334984767,195732665831488,459649822396481,477242008440898,512426380529731,477244156055621,512428528144454,459649820430407,512430675628104,512426378563657,398961164933269543421546571,58794086476,63089053773,55033827406,63089512527,63086891088,34536232497912903700562,204530908565587,239715280654420,239714206650453,169343313154134,239718501879895,459650896138328,486040249208921,521224621297754,459650894303323,486039175204956,521223547293789,521227842523230,21745864800,25503961186,29798928484,32174977212080062009445,208931102888038,477245766996071,490440443531368,543217001664617,477245765029994,490439904563307,208932176760940,270505364787309,490441517404270,486042931925103,490440980271216,552014705430641,490440978436210,34536448719079703908467,244119770468468,512434434576501,525629111111798,543221297156215,512434432610424,525628574109817,543222907768954,525628572143739,244120844341372,270509123407997,525630184984702,521231599505535,525629647851648,552019000922241,525629646016642,516831405510787,552017925083268,31947657349,33021399174,31408623751,33021464712,31947067529,31946543242,31945494667,33020809356,33020285069,33019236494,26576785551,22281818256,66311590033,67385331858,65774129299,65773605012,65772556437,67385397398,66311000215,66310475928,66309427353,67384742042,67384217755,67383169180,60941766813,60940718238,56645750943,302267762492004626020765856,274910391472289,266113224183970,266113223659683,266113222611108,274909317206181,274909316681894,274909315633319,257312835670184,257312834621609,257308539654314,556419732115627,547622564827308,547622564303021,547622563254446,556418657849519,556418657325232,556418656276657,538822176313522,538822175264947,538817880297652,279308438048949,266113761120438,266113760596151,279307900653752,279307900129465,560817778692282,547623101763771,547623101239484,547623100190909,560817241297086,560817240772799,560817239724224,543220758712513,543216463745218,279309511921859,274910928015556,274910927491269,279308974526662,279308974002375,560818852565192,556420268658889,556420268134602,560818315169995,560818314645708,30507002302834934255472677865918671,25962752060549764190503218990452945,3723878398533908715133967536339,35421856273850892062936,295012731564574974149791962,27451673835331179581661,309522645737434884140306654,295005647204103767823323361,3367337155829698736959615799522,1851340786573205404646491160354512563736803,30506011840789485172599468301488356,311907879299243541086212326,23909610725211147210983,4026765545,6174249194,10469216491,36780085485,38390698223,40538181873,44833149171,4026896629,11543089399,37853958393,38390829307,41612054781,45907022079,116561923903744,116561923379457,402469848453378,398071264547075,398071264022788,402469311058181,402469310533894,391704363136410020340699399,391706724319651455163306248,31289353326164871090441,33650536567599693697290,394124871286943072905269515,33945864629959086248204,472847183614221,481643276636430,468448598135055,481643813507344,472846644646161,481642737668370,235322603573523,508035851194644,516831944216853,503637265715478,516832481087767,508035312226584,516831405248793,25962752060549764190503219527389467,25962752079892577304348280902127901,2357267556681259372349974155550,101210296608,2476167837747515523381427867937,2525699946428766109927489311010,2476177510334501902959958921508,37635807919851809476902,305892768649057683332469032,257527913381994995692802346,111947714859,86177911085,110876397870,3050432971794649084212494340399,139587144321126226558567657786004550357399794487600,295010370093067964573847857,3733767402735228284338795843892,114094936373,461828554846805744978694455,473913975381508598435877176,2476177510334555939557612818745,494455678061052546466844987,2535607095586705494856107430204,2297839181240535331792960917821,295012731600610359648588102,2060145022143449308805405741383,117296390357397353511685126152612004619517305622856,2139382855178826834701491671369,2436553755900015486631912182090,113021456715,116243075404,301056917940763964056211790,2416744296976998214624686018896,291385511383846930658562388,36750364204313750999382,20771653705709708026163038458679639,461828554846805749273661785,295010370147117758516138331,85080409585223917500413821525277938012,278084965896596592349352286,2228553225847193157073919119712,3268312835528038054057002471778,291386101679666085457367396,3060342529211794655077981491557,102823137639,30830500685095895032031022117589354,2416750342639168027681126224235,102286266732,113023684973,2436495720376259463441191375214,297423793991242605182685551,308311653576219430940381553,28042366043830084112755,229723062631056051436032372,26123706470962144219512,102284431737,3773395991840173693419877044602,696981374102783336584288512231770890441083,110337495420,66464969889521584183671066191439466880,478750269027835068952154497,102285480323,3819501137640591749,101211738503,696981373615926277934134157719443315626377,37783490022612003590540,2535609512110016986025940717968,295004909280271238586569106,301050571450086497807700371,308304126367774272855937428,2525627403204806843238224007573,162185370026511246986551563982979010966,113022505367,27747218134252147839385,2535609513438380717716632736154,37783417958417406103964,3783299521305122794240196153757,308303240906006947791933856,470287788290532664729211298,105505984931,20771653705709708188292620749050278,470277161668759962972721575,67797605706495997883648211980384342443,301058836672367999631790508,309522645683378482124132781,301055294375075096216506800,2535602259293131225968621687217,2535609513438380735319826698674,2139382857244862184151906390451,2416744297419774144189433156020,309522645683402684265075125,1881890119114936044387171766710,24015571433298488652639064568369591,27009186215327559356856,302266581756288517379789241,2535602258555153365631918969274,105505788347,3723877189608053071708579172797,309521760077484981921518015,170161387157184808187556202357419348421,102823268806,461828407236833154376339912,3763492480381354750471275680203,10304702164991478401066422056653260,111948763597,301056475002715806500065743,309522645611327497235796434,10304702166201142054406405964435926,309522645683343295872209367,20771653702081897369456455469699550,37783526058004213338592,102286004706,111950074339,4129922732009881355041239863780,3793203041324257920268678074853,102284038630,309522645737421677652578791,284130628156466261864092136,3525797111177821447951515521513,5397352080218443683328783474561547331010957802,3723878399419406515654096589291,2535609513438380746302056534508,308303240906033340366393838,2357267556681259363553881133551,1881880445346907620353327534576,2535609513438380739706865816049,101211345394,309522645665377284733538803,2515715415833966857332485722614,2218609807291405805607284118008,2079960525695456527984223687161,2377066131433752064964651061756,2525695103050705262467712061950,282920816586794545225929215]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9810468968836056059655465012822763307810366359685496438054626479808845081485219024965905856843188919890419935347142040240393173264119790987554830189899964702137330841699361333117138644519092447108545507750218780538544253559324941892063382505961201437803830563288030831883452793850073322722215923442870420120959341247425240308970571119354495423357902424817663813642311861875849289653166075311057957421824760416675189486341821017291561823579781313599123953447044207097868126852049104581625292251236985497417317190427190051201183520952240592459117624274613036573009257367440907327380234577940002325001123811302706502036981978544602590761391123786986181337480363344827689438582607786022224586460469190361757926264146242603015175724037955612186389197865922315820776705694957533529898137250257603378978450183221435416849840420973985648909971722402346557258441109201081577793350431862766736164397623442810558388975751976955800464807967372544079758627602426306431506762137335255081810477670467548058510480710532742850589490327865544335828935997984717494140023201954456026665896073189071719606214403342515141077734604733305813940348990197145881218513682641282092287443787350339174048890465310917846227261485505320547091518042317528304374724600579046029817462605086863381329069375955647749263653965826358621321294718138818063690907882948701329522679127237097824040686995627395493638135055951572789455068919589253863957334393864082622265169943284592801232776085148247478471379445235675088526397817637477186279818091382399303645074490065513974069342794644202513360280389843849249673814671870748132207708659107218037771318911192142372467131997361765942473090102026357595291506311431482458454585418053343973253034967099571339118230595480411478207180143088400468400524585451377482081214271969512585014305478891788282312667819046726257474532125721398035806722091509550676951853220418102381910166996918436211300413238075639838744502876656300798290188669668999592663685346472918844055500579943187361384062865363927740990042282092829948301559018522421441674499503153994231830720276325454556635368408038673329825949019787476955927027112230722670905372838862752129270678588105131518291964113271713597633130205358694446173151927198162580030981532643154752155308791241970124697881314539291816854357602837780600368035813022679225879131622606855406733011214716079218986955223951247014837328864220448945528896640184536330284721504557216294170617257833199962108619429135636585445432708883270038836356201069544798934940351867536314669030647369745576191658828153742965448609022380231179577005822021906012711341410109075789238581768852473311922897802638127916603972124231695523848458182405031881079655121851310923063951584496489980147555975946282246102002995450885593907037242650646436771859196865788694380340857696155773889426996481004502916505637811552994476418481386724638961997589432134924211216710624695251864123416355149716153943795404688427888290881417639344906155000712591640068499788475532835180348937609702981659917725356842479382838122766656211837279485224028087852531452479032540205161405800947179845150886010379012015049556547696198211512310519655666392964519534595883374939132201937936948850773371307905859642698500006313420521259857115791924707938997373254439951441641121575667804997159561865424960548180246760604937352958256543287343052759961873482921243171476966819303254363125228723705318377062602376969181776588878710508917720158632038876020973709630455051877427530529957925158697965774157562776786062689030225629978949201176658933048770698429783860474856166038402945720821299611070000592266688335025788890360923362350359396181558626749119956494624727483652912135544568257889779015595490938876338932890354085100312447651631024716167652122060742039899640557989212633731349111353152762234200770278361740908031641459800193743424991985350289394171065327280991992726365802474223153652739717714446762043585171735257218724519831356761946332884834545732465763881460414078523768527171471341882259984450258763225342831009770009586680652680333419726481178655070889185768905385240076198701387796747211658265315136191301750894195790163926110725042831469150079377947962648363065205453088119034527094581783600412058891616266005006147060677297883937038973822730165348022937100514191718165029481170085539572175149119794692953258761930943346183519626264542073873696690861752373896806402)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [34536232493505190302208,297430878405763610013012481,2466237713242430244858865783299,3773381483992360453135567819268,2535592586705838537843216519685,2535609513438380695726400180742,2535609513438380695724521132551,2436495720376259463441191571976,2466273982050450724810612576777,308303240906033336071000587,37634654943360616010253,114094805518,101209903631,2535609513438380711117683921424,309522645683349892941976081,309521760131528172617110035,295011697718145550341771796,696981374102783336584288512231770889916950,3763492480381408740881655829017,302266581756288516842918426,37192960000856571286045,37488324078818037895714,309522645611314291016176163,37193104116044647141928,25962752060549764298616001279201834,25962752060549764298607202233389611,36602664210315653419565,29856974740725743986936144111047215,30830530399284500837764638853993008,4120019211105230444888229417523,301058836456188620449813045,691536853797654052926133066183423342973497,2357267557714295065874019062330,5709671416649757704383247672157579768784785979,3773395991840173693417729036860,70456386216624323759461067773664432704,309521760131547963826410050,111946928707,372358007887384040822149701,43204940494870398008804077117526118983,115170382409,2436495720376259463445487063626,461828554846790351815905868,3050356800613450062417428124238,3050356800613450082208637424207,3783298311641415349487571767888,30992789678531565930457468298039890,479948568225676996370371158,25962752021863400093056740364948058,3733781910583041524623105069660,101210690141,24989077512599129068293976579412574,479958604479581744309408352,70457359891139638563532955323616924260,110873776741,5709671416650001142816093063617878126127649382,696975387951878086046353748768250269405799,3060266366442401038075685769832,3733781910583005487027845075561,116242682474,3773381483992360453135567295083,1938453072505124126963317885607733932200556,696982703574227489305465605738508566008430,3733752895034952956850417570417,84415795537755828520043395091476386422,308312981777792938081489527,30506011848043778176258150432543352,301058836672297609680687737,30506011848043778176258150432543354,3783299521304960605267365433980,114097164926,4209150892753042071183292895871,115168154240,696981374102783355927101626065835537732232,2436488466673677722497690833545,2535602259293131190784249074314,696978715322273227601225813210044405650059,2535607095586705468456820970126,227305210955793596409877136,276871759909884336914338450,3723878398533908723922275439252,29856974740725743914825768682164887,3763492480676610742045980365464,102283252377,2436495720376259463445486867098,115169989275,2416744296976998106867177788060,285334240503053957112173213,285334240503053923020870302,3050406367162404153154442236576,301050571432061101766021793,2436488466673677724694029636258,102821302947,696982703330828645146361929322973008728743,301049685988345562901713577,3763492480381408725488492253866,1747775317240073441326516306448485392192184,2292419178002394448254877134422637060821694,213351479155282403686396023352931914432,30506011840789780536712618435154625,111947453122,162184964378319173067663356096038965955,162184964378319173067609205144074097348,309521760167611944681116358,113021063879,3763492480381408776077034001096,36749337333016075899595,67798417171261757632956485501488141007,257527470516024240295744208,33650104151658132509394,2476177510334501825987165655763,305885979562621034839184085,114094019286,309522350517430315079471831,110873252568,295005647186089369313841881,2535602258997712979467032629978,461828554846790343225610971,2416716485041508486718147039964,249922448552422044946299815446302036704,1822468994867658184605565194977,4169536812676645655884194386659,309522350535497504375313124,24015571418791378817272311907095270,3723878399419406482655862362855,3179184781248341435964895007464,372366714822651027402134250,372367305118461386107785963,305885979562621037255627501,30506011840787714231125196656087791,295005647150034184015811312,5397335743342004957008384139956039195459457777,25962752021863695313052503131984626,2535607095586795566837647446771,2535592586705838500459016655604,337295321511150753755042550,309522350535497500080345847,163514598081719703039442609691827180282,305893801864919384413311740,2505873560773080497867812836095,34831632655246777520897,3050424501049698372594478256899,111949288196,2466271563903663596975080739589,3733767407458171298338078069510,297428516934256594264888072,285340734711801393967174410,3773395991840173693419876520715,696981374102783355927101626065837685216012,83086648750900355681845256572353123086,189424401348636873194902144500269454103,84416120135595684984141948115236295453,84415795448678549124482310457865507615,3723878399124258614864468775714,32470161148251430589220,2228553225847625515833628431142,9220223581589710578770566136371729792775702976441353769772,99063206701,30992789678531565876407676504609582,2047375332365407684828060050160025454383920,84415795448678549124518348053125010225,454574999821002989960434483,36602447773617727247160,37192743713720954688317,3783299521304906568672933286718,26043881735241000870702729293337413,85080896283817780883480220993607144262,84415795418924466409405199440967668552,3793203040733890052314860622665,696981374102783361978372380764608531010379,3723878398533872701733869458252,696978714916565614411619260651752140182358,2456363213788789816722162226008,3763492480381354750475570647897,114096771932,307094608108371947339879272,295011108088938300936131433,85080409535713575534610490663407588203,35420667275173707649901,36601258895891119215471,20284846164662158320711406885868402,696982703574168056086794538922665426522996,23909772878986988360570,32321614270791040504700,304676756469138290944414589,162184071318379423143221176624531542912,5709671416650001142840272022768066078205547393,3724005336778040008708384887682,25962752079892577412450068075025283,2436488466673677744489534002052,37191554706249824998278,34240472037204135482248,3773395996563116707419159270281,3763492480676610709047746139018,37486702611429177889676,470287197922664710911759246,459410703171527897864082320,3723878398533872701722326569875,25962752021863695313052498836493204,680637185043761743939122031412482794525589,30506011840789780536690616122512278,3773396000105323967916474635159,2416724952245188739340851319705,270826834600862953365214106,696981374021653709050014098948264025002907,25962752094399687247816819125556125,2466254643221887598878313485214,282920816586834127645119391,2515763782460643935792207303584,2515764992124405370963802002337,2515784337298990676845866587042,2515784337298918619251828659107,2515783127635229241674271888292,2377133843235266650885569975205,301058983453621070770017190,308312538371308845818254247,278084522940507657128973224,2377115705658155273134339330985,2218658173032152669816417489834,2387030109256474011974443537323,2466258271770738349567987487660,2515764992124405432543969350573,170161387157173928150219493876086674350,2218641246004390527169610978223,2278072040624558996555669771184,170161387157173929478132861205995131825,170161387127454900299108231414214890418,2387030107042360282587636503477,2466254643222374060205836932023,3763492480381408751883483222969,32174472690159777059770,32174472685761461818299,27451601799733551109052,34535655966782998516669,33945143970446965806014,34535655966783267247039,27451890065298370401216,34535655962384952005569,29517817253581004346306,30107896891158669956035,309522645737445879256585156,36750039967126250623941,31436639013189729227718,360268454363168795297649607,442483380261475680100225992,336094070185619924984599497,423142632912737698656752586,423138205676134613663028171,285340291935918021595534284,406215605402765844656952269,406213243949297436000261070,297422908529495076428682191,308303240906033340366492624,279289906697023172663088081,19554540751508868847479372302324701,297423793973223807016080351,1257898213499540007081870234592,1257898213499503969488221246433,3763492480381408787059264885730,3763491271455481050856539722723,3783298311641415378067088446436,30911660032861337989466484223644645,35049271596843900279592537636475878,493256788495342665231176679,493257378863210619048629224,4278463442890525758129441543145,4209143638755366494641562391531,4129915476241102157048018441197,113023030254,475112864947218479671546864,475123491568991181428036594,106578482163,106580186100,484794307758040261008233462,484794898125908214825686008,489630601404366731524510714,109799248891,282920816586834132208522236,282920816586834130061038589,282920816586834126302942206,282920816586834134356005887]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 79076597135744543422649228683837836580263119626328896941660889666414863874348208751977443389124658520490627877139542073636531549899272279117214830091112460399919568986936057153011699552193466731998089262249093404631571763871705318004329106140247446751712378008589888848595932909524226791711112101398667365198175461486504537082190807735282563003636670702125396911538557065250069588271001259559876440244545858514003289628992252794678740525447245306721342968153437657975550958461231556643440205358790912445392408579552525379734193844999718317219910013916246280333877068194447006239794302697770545222326062438456072332480378397836567394349411067808787630255630374535501041455327042624765718728710879517610056069125146942820640983569445952810020515140511700135315833585689613951656824337402196114060100104729726122419374882864596221573596049977376094973443016756440947516593611685452236649825430695705946811560021010637441617099974192971726826389102962290686514289486876952531324233615935015271072378993222632774414997604770948579275302933929873243998382535073494869763273912283393302041877758165906872672604025766876147442654225272234266829791084998554364606190676091531288985352330284623030844830882265634551604459780462226890784408959666976683587844537153632664023448483372761422287800945111650440965404977106875205523328601553350329251375969933669893655682914353311474759223458420946248383978549037149036202403224665104978094676490308844341799330639590275408587575439991763290859774364421986372858345167110584218396174952288086663372468745454620512004792600608137666451357750887281099722126126394212430669010968284684650116959039006346939700620389461144887717171952798541505967327314506772117205725946793510528218103602116730430679570087544214967269996085619320331896756984733647456782659666210217426213370901357953487554819790273977420652368112766718530139822941414426761108967139567973613737283830022981593078133590909377990190841609808218953026887379785651235346805473913830295098395101430449273848367857841781783960095299174927368378493862462633567771498728942574545627964064834121727496378709702937030478923725355948895560967306671695856343208499072091515550024867352783412693839319278956987789083867214409650531755723100186210214545185644635643606765664354388382586890234298718189834942774870902139101865993331737544148732675926143891652814393053837837710122053556195512057758805350237717816347192378152656004725662043915498527674781318124337771100828831256971115384295857284182225956567864464860380993488361397256089427795414299678744579868492833610600217673896276134848091282446468249004443047494637073557207352601093309596747790036131078369324342941553003476295910374960155131490309551336574970462850691738785121724596479705092281618044423006627495500417894023769860707143443192091646626670225247013758716045678965722628494941248807193285331572423788118301683979278195816466832838081940703045755013176305909782333805653021013906965782326762756268914374030730820224072296534785992520975317907025245220117332444278540669087504818703701233376375307312117434027560121804569722880136163353334107204138715587398888246110055556092713118136673543956833219935514029755258156620518927483658021876960273601982911830643681337432219768010197736534427914820231074819695304119453098308182665809722283354819276591668622836631932748229115671944610498823246992560951450382653346786707584250450425213197152965344098916473792694879777552342357481737617743310317739870496179674300511205087248867698717696627060656804199230192913201014497717055533761372263208281141359628789818488925715254549353409568331837569079472393847895719751485226581710013300682079970203520235813346833036673584986905376636034429131455636322703315948885211952448755325365806053800080914185895110421441274464752309966810610507787803846103992273455410270905175438132301569950775901697214761826114818459981311347626197668098828251831157990088751504645166789122067281980476791489096671254726892574095649243076399734684)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [282920816586834128450425856,282920816586834128987296769,282920816586834136503489538,2317687329479345252833615614979,2317699420803901020953556882436,2515777080644479552719444317189,2317687329479345186862916965382,34536232493510022730759,2317694585100622562435784315913,2377127796244516961926984307722,30255578934535570723851,34682797512225863111692,27451890034504525222927,27451601773342047933458,27451890003718199645205,309522645737428285192541207,37783417951811477476377,36602663928806581244955,32470161148247404024861,20284796639806441709963896967468065,3723877189607998938343701517347,4169536812676645655879899419684,2416677798529620899475105158182,295012731564541987458782247,19797969280834683930549271726265384,18661797764309604744737698552288297,295012731564574964215747626,16771489008522972374407112842286819687234540587,1822460533715320677875036230700,1842265155458869506522899485744,24795342688717003559990,291385954105665107338073143,278084522940507665987343416,295012731618624756815860793,285340734711818994744169530,454588134028921648417870907,308303093296032159240262719,2060145022143449308805405611072,2436534410725430145565474788417,3819512132756706371,2416735833167861145145346495556,2525695107773648276458404779081,37487134910811498943563,34240472021809630516302,26043881732822558899625518589285455,308312981777792936201655376,1225164080639384158060621961327484711277650,252573927969500865359264574892102456403,85080734133505068915752721102109676631,167502525477800362327216208234809529434,224878650363464795152618587,295011698492852656843920477,696981374102832883205835612903788915725409,302267467019820483630142563,32174472685761461916772,2416739461273719753907621893223,27156778182317086839913,1881891329073773311748234581101,2416735833905766943472515978350,156867889997223168094324776972974888048,308313128739176798293398642,169496610900009478621891790992784036979,37635879973039207879797,162184964348604980624268238839980659831,295012731564508993519981689,11151717557364347468132089246422650823326372987,2436488466673677744489534297212,34978377824552296486013,85080734004727866412452671873484854398,696981374102783355927101626065837685740671,19797929666752836502499743209002114,2228558066273847025726294824067,3763492480381300689674970961028,277154422952952319775224271699651990663,2535592586705838537851002164360,37191878778482661954699,696981374021653717517808020985645850989744,277153449070441320806481346283101099187,93546855044315599650320922203565917762140646479030,696978715322273223973710376501422668944568,30845766654107052020921,3763492480676610673863373526202,28883300214535773545715035251446971,28883389355890008650011861386040508,443691420259010822885676221,102285612222,691536856150918693633862235484001953682624,277153449228916991009379161167478527170,16770857370669050256152377948602193532389823685,8296813755343278366894790560459861962450572488,2387020430027524740010880537801,137392350042975216408001975741663647837767165318360,24339961177118137820708011818652896,10304702164988673919436088834692322,2416730997464582686614689027299,304682365432396758633714916,1248192556024252897750059400435963356154521565572306156,5709682307679990462751960078178052320597382382,29856974723800044570495395517994223,24989077562165678022353925388539120,309520579431788082558932209,17039762110298981498460749315861600842341094642,4159633292952730481638818845939,279289906678997778231399669,299846662153940440689710326,299849025048558531348534519,2218658173474874527585446728952,1842276038448171659950460376318,37191933081186291553536,163513705180270131314024230653755331841,297423793973217209137468674,3921925832277013384419533460740,61149356139072222536005628373580256519,36306615475246240863497,33649959783549092664587,33649960036439988278542,37783490024808610927888,170161305997832209107589792235242362132,309522350535433726526887189,305890702469599640033039638,3060328028448395935792596391192,33650626648388334130457,2337514919485481402737951380762,37191734672094974874908,2047343430893508856518516177117276456228125,2292346735076584550212145894468149568476446,26043881727984345999176293940335906,19148892559436573398894741836928291,3050424501049698372588841571621,593522905270037535316515603550956085777702,31560479239759029987970100188419368,2832520458062155433599218324778,3763492480381246525530747344174,696981374021624002115110838920198847862069,26043881727981984815934859117729083,93546855044315596080299903592860641317021302986090,125702878592235477743127168782427186010504538363244,46408252830408929341499264303007927628609570477453,170159034120305716903096051452288177552,170160494651867588470210661073063253395,8544987153392769481805519067853298435318809707756877602567036217785201465571616353072309697746347,924976721679815557269786285698042323716898206401205680,421296978868305387731299190199190051082848363810189700740997420483,231610463506376477290475951923595944648210532284566764699865749941797535225297,308313129279648350223537618,377183251833478038060726025972539561734775552409867735,11419293828651806548417128128439496366362531296,4040787420632753455921579234786,1125473186273193690495435806302118689965776031868655078,2287986436843855914930518726119,2228552013379490587304383485416,2416730997464618722024078579177,295010370147122172668810730,7847143503973658284911748377297404048158097499451397477871,207960035433521264924562928,15543115096425056553631757708573582789581727054499170302712117945230142506616700540405,1897352917044263075080710948136616231987035709714391621611611999666940990987441663]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 985493406387557574006236110253932076067442198824551982305092211352625769351812148873261606423199297084236679271028746826316379479386337864638254061579535796819315928311034684745698882672087015698986874538482419094077226117262566141167783035753228292934409083514772291935157941360388696627568381782054290297111287673330514998301633674158336261859482090805950768383464878136218550262686224405595607430780796020849380348291507171568726398678270617378468172416804131794547077046142146237717736128932447601145588245504205502321973669332789831732366159659607254465789372776755076150399548759363490949693541437261428966120947359458850775752179092055079668612188138357435799808027676309974191441697493808181047311298464245569092570140676957906344639004078649572517052727620108781773873643939360559723215512417448286789169814297764367646741420757911679868487221264438412647094038316875143750842255146346335147225363312470634580868337911725552012258394550421170223504581231171164278604221046955850824144555346520690051193593405724192142117045533586013308797111119330965571526570955588114639831133910088567187931846586422527391286246875945922912324469396750755823113039773038946201999897614031923497473624164350295690469027107032520908821891117655000998767893108690525427484194678915576275764552024784473249895178464409379545735542029889151675707136794491500112123321296893491823301937509496641818321468976754627606095211546357185128162634710051766155167652813716011434465358507932854540300390518570916884146386559545329391295228758523197844740861195665519102763398364882553646769290578411267592879025726810186858060751568569903959051455386130839450097072271983555052377751604154899869546855382748457443008964188692721088254409910655200235629553839652591185463930699972176282461999185604535034986974051736435733479908839152823716501291077743715918266791314969565856435540095602712438138386644169373150414830420745752010337714110544271477585982098970764539055198355192495137619439509503131870725546928832628151636589586788337196841067673172567010770747283333955231107870542765557370583073528950230544450560582926786128310074537112592697996189659333241771813291352353274285619701749636788220079789844167694742177909035854562024925179397264702066853595729298033231071228050691144183016408234298539517985516349931498091371363689841553778506084218114476627409436828099052244886719156220261861819899580322191203307220148700416857791841997287928951006123217284618295677885398423724286895433297465586469492537607071661011825778366632873414891681034209320115990152364535869778951453516485643937326994209754594629652561780421153350098759261534191028562135279331543091759086930535542514077364594060333244550032941791955613280628947277980487147221058149326858209485255025529777227158320677901363325191766570865351000924546549138255226849277457427618480031949482066991045018384508891476123538753209448008660477671092909480883487318397328830580696172278208388552987330776902234445854005871321363564390049999418739522873046294258539045245981587193310364111554843830900011300986536505033881773930333299477770343732785956461890255171160854929629443408186500307605888662613210672618678860885257472910927861356634146670668916567954151905607183221887549348794005307221203737810319827523052271297293975648481994113305119630550752785083631758618824109459300326723453213807375450322501197848541336807321180047728769003310718)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [83086567542033778560863185592665511494,6277865076971679441790577724793433087392510663972317599336,696981374021624002115110838920198848026217,421300393660841979933617834609079556549350546253480875848904251010,421296978892927104861524948249558377230171559187690952824814802565,84415795537766710180801705832625772168,309522645611320897482626698,3114336275600151880454695419760004015433566765355146352272,3733781917667456045622029194897,766328160516739552402115010499052407899913646372787874,64484666840084582454423471032291251503201754300328775859017403,51427853865772725752006452586979399223144069733795802490246848,1290497625200136093030264711075483410667208,1393966070788669390434534026821494370014924,658856453806637001160085835856969646348014,4090308651047897095822404163311,1897365582024259141745316725797023037415168195554715881000716376207558152091866866,2069121502376488532258625379062502541661949,960849642022673975948665483648829238637248178561423117,2307797108824817486477393729297,4107742508908418834,2436553755900015493231129433875,18662045389796671472433365094569748,35450820501967225824531750288106656780908761003764093255088496092799538987,957891565295864042228858342554608044020040743223531315,618774197729188039111452808499094287407424730807013664252688504646,5068998227797508431379222899995709783561373257376716516980349107607375,25962752021863695313052498836494160,5397395639021407137048467986849182812005930834,295011108088942715088803667,388383270885234380980904078777286182427467937450467215066620925816,276877220794723277468211065,64484666849064781495409871360520674601691697857818893252990864,35450820506904141402783642273588741196621285682967546881160772871524095898,421297581519261536469802287523206300663539271041809421960327534494,1393956766192847479056300950528049389836197,2535609513438380746313332135846,2297837972314715717163786213287,159526183382859106899611852961393153960,11419277493768641373424431439905300105243662249,10705354159050819778093613131501812223366928303,421296978868422141984437060309881737746622089294102830663191762872,10750227881988693618527440697211070297596041148,14317769954312810470432880267525727245499635681,85080896432399607344587011642351163363,691536856150918708141710012686691271153650,289508495854948972540451917341417345177684652948978430911820983231041929975800,22828738547944402824390112778181826738452874766630507765600666724858209851857344043007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 802010815415464716610121097572939918758493911533299069867207082215471051037501692360182148852699670541600391377422824551137143857953212772613968008914974751874363208974835703332693682951447873061524124467850944842743444026794408161942136153592161754373286821402942792873230549055323201031047687979070128802601787175738929212858258162019990972461910804447481707844327645932016095896734841970815227726717609397768536943432216613985877093396426934648465435811819625219740906015880263880405653780605179889987158435703204366902199098344459431710322976739699271920233029705608337982663075054841834054466217181615254125419347476841570828987409041129090470042651567787651764129026763761245332854032315775331004200503736065593187364612804641963730679662156014728882048041375152549004866714036149713122830285852376097521586789678886644127044413182796967847699325957415954035468224146413849681913851289441791091221605716937854701976175637490571097021868010464846060702537061970138547742810991630160053384267837272621179311298733983981368615219447447623731954393554620546569185866670009393566628211805526877222566242412050878928748627554945363060072018726051545834759113715965378423536243858529595160674588665828061110932350552800103058027268814576069814514394270548660475455200513550170265569405886412598851690869534040195244750561920904359057112336327040526598934656235123961671681223166408171963514981777018051045791320647179238586496762794259403256589308208605764396499247266157580589881167943342590334681383409169777767711421498181904725432516555919975347806970622033560975507337152602529023998057801835801459491079310967003260946979236398065212420835919912033719102119774286574158431612872701022099831153566335223410924425512422347628372998547564614034140528574548731904606504468318382874671211515040242934534239301625394588721599776949287043974029585074460395279790822038439601149961047193656196966923779144192072275432283700116448709249429636138718892144414108753877375602537623776003837382576822851186766231692082906566249086391469909615704601073470114899242346577859207734200277893391871299428228004033617061261098172363562182022867861478716596937128022250153746571456969565750788895655069355928949128531186700622066742685593743948733973740499444244331867517438252092234481300523426433340459298423544367758682592141943048174041726022660317996090078837965582374709857866799932346136913822811420333511371424626147122224757989540042224028728803900764977088364258601470126174548384583971620863628936515435743703933207027615430284477014507588292038303780079342075043831797228018640160107226474990409350345601559024524867056466886300913003274662445969771555997375626120493860124271493037161304182269381345279413010896581019911505923191737303835023441058110333723622700247110346566490971270199017254961541810065390708748040748356177777485985357937354629807611261190172204628309805193310882527821296124258128909996)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080734133499023252970383310096603174,2218658173031648205083621791783,1393956766192847460916805665966210917668904,528258390753928002138925417162701116137395537463416005314737772622,64484666840084582454663032479412808767058888545878504746489965,45677323562231731524274072920384882694458347559033,64484225427473747815834327907593626132405267624697049567107275,28272761660136315642065818411786830539788260549596203303153163335210277081,291381968834106118040459484,20771713119571840106176363304360161,64283799584546728841999718830768313396228362120163582505031913,2535609509748491449034037270762,17363723549675898017784243936893163,309522645467177120492656955,309522645611320900167080252,231612009524445696013832596152878648134980498386481438221281427060297818708285,158193547971970129710770387913176586560,37045314008291889781058,51226986610244373015447744734120921482117161063132426797914437,2436495720228595432264582240582,5397357526731373475494443725714463767805499719,295012731672674566862412104,263883642161099218228120454721857395049,4169536812676645622885960161642,231612009524445696013832608129519413746961458574119383126848328371898747197938,2069121502376488532262019579972065099389427,92813650528371350001657497134685835776503600388600,960895682044962596996555443644182811170783856104839673,51024843995122120673472849095310132251610163116677209457957371,25962752021863695313052498836494844,7552694815132951730568983559026186385180797860473195207165,766340952135603198921321994058618852430813447640127999]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 21201550600401545078001886695197412436567023622761475352475247544662603682373480811890421822371107914784674733488107362975530350668995496663360694982617938698499688987913816596097732577695067295865789253594842228222340420680180815044317810911769072790601712056223671716083928085092651941050341492260586593543438678598421542358043668090930288444624895788525393856730962472009267942868670446216490887463652117788778158297618472253337859075258505568620782658356056161955300069899780973494236762376082707379707215668681400937871144663893468871504182152601240210557794592082078691494874144878199664127892078222258655462054109238042810663258161041980607039559642460794248033364296582367232105148857371471733507248593311666309195581824986467177106941557227336296520336941036904962320124031363351589295002845046769002683476469238785433211474375606846136856650424418836334824469142211762394583120743655105216284938112338033228664491197195625078995957859728446710166877893737402655608959676813346554566915364205490290595622696477260770234142192162765292225905617425435126755771335339995395938494269970815561923334785290019527364073042177217274159255777660461716037865216711548203849847559103646947497328091069056424777183275070784176615886753721702680777397806225781385226167001066815470350268467236803729275034656494726617616033331105604694407726633925616675922741620895254058382993730989785217497927368464257614777974897962873982253903022851602667219932673023840446064887116933619701049295377662954628755733450210570284444165245898228008003094418678268777086172763297312262840055204900282680321100863417226766782969798419436294731238173973760112682884911845312150151974708936119798127653858392679225010641857343733699239229096632778612362460753176221153709237817221789336276096112725686313486281944145620991676033593329826872430084694507305770933545201667662033897585441750070702517599639883822256826260627353542882956820968766006638489816229672403845829895746335268035441952606299802049664453118707248404162992759061519431335561729577379195664018778260874964002320723271456798693214411271881259385040221115932361144091916291488575557879251686617387935940261639786082522110584527232662106607966328817396758472825822968381356301854250871388475111553927899806474304414582493843731672109975519912013511900868868577729961710471132810851057956179973970731058212543021770427757366418446241901226078788603886940534749048067520548529216979765271477910145979713989417080191760462835828426660121148067834581429618357703942494678530290038005258701171144549163659594253821692721550975782102938075645944852409399761380371763862539599927063106776342117615243858917860399826318144546868159624437531519695211431643879042307034067055990970661263915582592209256053789051153181992521655663389491744060082315585583453456043574262397162835177430395196962009098321001432972103665859187373622568052997616475082786315716633506552346242360226647052337166156413)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [28272950381402062501688549335068194345099314313548219317188872326255221420,85080734133499017202366262940108364461,2337507670653596706381431478959,696981374102783328122250460749541778823863,11419370051901996838603929705023149524895210172,2228552016921805888008971623102,1328615238961551985240533201467905381571263,1285058431381436252327498250248367411894982,297428516934256610371115719,2297893588806168727225953852104,309522645467177110828194506,11419370051901996383015395632227724682001849050,2535592586705838493862751410910,2436495720228595412470688684789,28272990821321661419532480141396744128634128544920611364170507873476844340,2525627403057142792263425628981,299849025210844260129282870,1350402617231220314772453588674158735268663,20365995605281247586097345128962874,275662538654002191240338239,127330231031350446369201726148366194342405501455564530655713672853162010339756762718968673,5709682307679990442941291343284903423822797677,1747775317402372344328459111946112991107956,5709682307680071592390374684877676746204814198,760329427046320305892218691356038642425045760763140992,766338394284714082972500371992590475456031218698328966,3451291179365035556693024920439352117874313368488450406553388391373720,6228780282137381445522970502033270752124913022263361018811,593522905270057345984512122461195089157074,9006469471060053321555280466484181,70000501361351699796545686452920597293866187929650929657568159853963961419928505276344275914535672806,75529227005228871135702047815395484618445000926974101063670763,104453905835244954027482255566946837127210457588640292028088700534079057086856387109201045415633689599]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 462662749716510158202743449318519540223001738643964749454191942937004843032782124008191998273107033340440401485370547702859154375614113365567584411913838824937383950929278675277190328292140566468140310785995349449391597119273572345633626392182306200590714323480186895218696158793163359859000619277392031088964467783103688790175569671413421250357103546363213760741950432976982970168131861914031615729600680040517365604705225611599129020995886023664157398678783755424610978470077218333477770639456693634022597774931198372176684638398353239085106814782880075197114210337413703186650001141321648101560149670528071453727450760077647460489670141737922405334675089527208886984670267804772238650098809963554441879199778635226918126694246319520145838168001568763542986157859468175021093519782874196734018272742688070965638857907688364447613875392303113597807529698446401525183786736751411404103933231276677802085310077287682316688976223217276070942291621584997537016037098371956676356060421693000962063054653004708502609004610232610685503297726631984934186509694781068492610885371654501230028129586934114071314297427545078975054391268274218787126638365368498014000192014706740494672232041348989229358573081303277531499529911603604008057042172227094620264699902165892050749906744995191514672882630995801991333605283151799104912095934133973740586598984741933092796442679269478711882999296457926523833689937758825885046219923079793547823592529511127404775675814895587156878046911238728227408720006843416602302324334787385515509731668935179619885022157015746525858864339174171580079006432141070800492547690477141368226379254282162603714562893238296372084967932361355512751129426900719292765811219925804514168509282613337499288505817102106939130115370800510135122738968129988852583617927545101328229092410986902530988677517419313227489996527880047917929615219995329232887671156390347018827560669569179772240554871933408409992978178144946993129837104420136578765040707967425467647180868785622130392505648014161102572807431525680661928185319518052977056142373848241824236934177298822043765050080700561826986509658738254341251302374927811272715201055120521471249038361846853295953791913765863132701363538894027018165114003774345866471846481766425121334180121697974255949239014041314264669573234081220758023293082475056707006542586188144558498676332273914109016537107305994472445378652142648635593331061720595353430489577233603117069815789155369929340084493538883619227401810628303303459948882450168494203039595916026229813820453001764116550618399343475099734446480403717189430889003831132490892579758191542699089660490898290131394545119701672955490933577063977876052985424069710644782960180510528357697247492431414647560671409985580542593013264480815466712602445340888600503528814760550766833609642144784274749688926391010229707041036140825824866256299083306589598132629587377196239473)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [164178806342233996663005610312785009716,85080734133499023252970383310096473146,164844069486232948137899918192171686972,680639844067660772995213827211660831628352,144902403829043057225597377790586199105,27452052210267646139459,2387033729982698209565729758336,36455018197933184130178,20771683409009863266485343301344408,230932283598560457939295434,696978714185903634628921937929201616297163,682507386077626645834726144564921981453187586605653198,298634195586411921426685174,224885882604043194320362743,34831632655242214120697,2228552013231916634714707074305,5709682307679990442941285587846704831793700201,25962752096817538851017280992877931,231612009524524680634392141769044274904719391425010531302170964689407890431378,2436495720228595419067758452115,19960198799949681851031539308764564,277154422952952319775224271699652517272,170160494156687944946320695407741443489,1344952781555580900663342049820312482946468,5709682307679990442941285587846704831793733029,10527198651931904447055258447321928490314177961,127329198869883305682363872388278391418337376330202135378648176254866937653219089192000950,2535592586705838546639041895864,35126023839124121132475,5709682307679990442941285587846704831793765822,93546721228952710131073135315075652377770800487874,281713513756401421365616067,19148862793258991468654534812245447,10170152575934817297807161879746291270785179080,127329198869887829142389683753471063870759692835336311776548919500558349301396857169059284,1043080797142084040151360688977009188150521925872660584926607440639897632244181499054000119286,6277823172796689544548707099548696280638272838306933579258,3208608865193019146300495441714464400632845928362791547115597160455679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 306205819977060382263503071992141025406390889289448908053462290454081683191430523610880577189136203043735748567874203313042810096046608351850634278208793297446395010640054323908433329933087281341731116981691678928367378652280796851290575093075882349640175086027883926682545261582485748787990827337473471576626497640640928109139479997586260602941232783207357864955463768122899004867060344064701963046754651049173421188103351146215190231202663171407422411722273001263982827060948205193991094338976352645359057034757331682968545080860903662781168404410633708943498349092832676323443999483377718917745811974657667872044618320719097608170294586608190686549615583635239299528555645149581380727334208821776482303191801917452252608306397864991486434674673430518584116417558523780148290385770353817987442645033591955517860175821002922222776531358147117143362371901869441096500354058770615505912329597243481937283854359294422651093825740152438495765624902961274008943620152729283455601459418037137012720982006164433488679657337335282694367472652910265903781060449171711882212272852818482791467063577404029045513660484516710303641220392784214635309674075779040117744039556211798249877180546677659082361663021017785619275971673695478897231104829430486895900042663643200258215930191028918315749686365400885794803172642395199936198544796539509450706961644901168341413496719564629552529788038861515985403436361371784512081224955461325486998687751083878642959387810316234091073159270233944813227412397821490830030763382813889408065485653794679137481502887231105005926682610831741760636018601270945565034293354850417871035179558380013266863062282945052681062320115679501988477509417081470543949257034076073761405108262405595045803420889782197651398884891126100879140740202698515725563618591526247677739248660751466105777185360289621944777351355281285712059868934175173093989600645932081291460451357552343101568447067979803971843997063745140001552312155375434239219199883710019487316854179172032801322151899172933441509988616275108740705600870412385940754615548035647585678636567463943266760764655420611367296790671336305566112604742362841416221064331022019851178269644143768652355198082041777030976614131611989619400614840965290821150858800417085682908984613802646457976319018599895865014074004606885824037885691076854914831654436218177956389470581478767688700062668293196819560739574108189253833307319135409168583720912359443317825296997899364054631244700251684689198678873924959592619593286313810297578783696350631040961061323647965750211788080375196472137706464230360833182544852571225417211261097330127413534678774402561185123352864087406812108856011057639339504677490937728206210829188709755653770535812783200328751681093450759184191690237530776791581214763135320903775516309802905119649178785486609517932264179510855882771125818624222694433897632384062030224243420765316032091529052871691301239489591248038418628706883009128697589)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [297428959638095568348847729,696982703574217583366856150860193460919923,2357267556533577324573147832002,20690504250582622959083716660240067,691536856150918650112532729344155108449989,11240887867063642683024572968627634448782270276,85080409585228759254296400410623385478,295010370201167567220514695,696978714185953157066639443543868482527112,23041728512206245164304390127394701,628608254103506612568437919512816461300472569293975172124856491922,309522645467170511610945427,309522645467163914541178772,2535609511666376301565629472664,696978715322273238481558189741706977779610,309522645683378491520425883,421299791058928705777057250366631065981079851292792248266675462044,4120019202840044132796371836829,3060342529211758617482721501086,25962752021863400093072132722433951,272040040677724198036316064,286549217611358090137771938,35420775183421598572452,290167581445112009000787877,290167582453918325531746214,2535609509748473419229479870375,309522645683378489909813161,10142403264407387126731452154552234,1285060426603059688532028966447478678036395,696982703574168047623575859793126546120621,45676966728519847455252540986664868638207768666031,295009779833293012843765680,3763492480381156550297638576049,309518217960358055976411058,85080734113695610434880810926968807349,85080734133492979066594167933251493819,10259567931478135297578030589907321864631164862,2416720116099134423836301369279,85080734113695610434880810926969331650,259947093583189105867268036,276876482852898333780484037,309518217906306064357269447,461828554846816746537983945,123626479682905264308842688850356740044,304684728399169200084918223,3763604910925408868330158858192,10348711022575679704993949083652350580614832083,10142403264401336522611082166312916,35421784130496021438422,301058541308287839143501784,28883300220580402643788181124980697,2466275195846841296438855278555,691536856231969060364920366684918390988765,301050571432054504695734239,25385746407323602493412,2436487257009826217531498340326,3892234614885201898028365324264,170161387157184804055089144904447500267,461828407020607583086944236,3763492480676610735434146160621,3050356800613450082206221508590,3050424501049698372593137065968,766338759883163534791085469258543203820867072705765368,4050661917871631396599383662586,388084079850297963568537595,3773395991840137655824617054204,24989077562165678022353925388410877,309521760167550372834746367]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 118073229499162345502999181660838231781259466454678126613113411830546095978355238306088739285007942883660953991636667919287110440215725061974702577666097696250475451187198088509066711087995035809623099065225828654157279444334646942374881980428007203166268217847941788926141796307140709984442359848041747807889612746524284204871749013561621482497570082568853033828106797980352903142162678642883560638448473881717526067794207510770740981912175486261893440659476572500676090314090422121740501355165354779003076886427155712013723158628430341319248719705931253374098490487228479190776723446786007259316858292102647432163635114549995448864118639258141037520773338756898314822810308738468816837718658206221286926463610979438825176507487783969670379045774904232162041237656776096879282538649123811674590673067366050806623449704091908020806744661473553199497438759090060822108164980545009599126961649235031682606740232922811873554654471733431190584701539097021273995494171199586245297229119760959262594081547049941464132182377221652194520641754432954349871301223909564008198900105239211376031001771485501922451838776237260606585473427169052830647334689593599926174200985087767281434557281975857778135364868296413323783828871378224654551873467379068318418893872404668664588894453001504243747601932230295577531228181021552286886511027384635654748057493666258809059068590459542952107163078033497782927307049427057856040268078051048592371340353566635190265441982225871031936245951720876459387959283336927826783830743771926832224683590546493773292473524255973194696921841904546227816920112457954340987899596641714345233229853259774393151698816039341386087431877667223794766271756160117394664731530453993277063448607898360470611122342834366447389801956245408526147564029561881290352533025986627084333331357500798164658565056291797526160182308334335295790223158168838594352224481657734505143716024550586725445071674458011937709823899953836381544533960321550496588900927858553575584424996600724820701760586111044500393120073997497133759920144850543490469496021438114780725946741310865610550813389794456759687845658948391908454906995675674873463640746442171796011970976541932014300720384251257262982406118372872722769357960581635660249545822475441761482678789077307048958314121311696537601176196517415263084715058233967969573384228513320123986546305542291517186282641975975170086620780011448367218765498034841703881432656319576064656048899394641592602596250037905658338098794915780730287340045136608631556322964206793354485459825820324507565052315518722404136512004393292120186782610981089720519474610296655741381194431210029032515251926538647818118904715961065275597417194558619635991104351901281026421939866424239202700990210874061828508014767626783808413541007354061564977924159976632403812771669946740874390127391493089416704956320735297974690743153244136507805864534703682857378948764921331949614636168516974425754292028691988251139989132819673422121572497049479379192313072678877325836250990702212812347594107001712405447560693778675512134011087225056572353098395366698528179681482381937093178351965708273884778238015734828612734825959718254254322664628108)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3423140386208718849,1372183347170072661276595416189216237559816,32617194547928806301707,3763488853161210035830299435021,2416735832577565334785567105038,2278081712621411723947773075471,2466267943767591076960090791953,455773889440793453876879379,84415795537760664666133792166649667605,17525824341162468728607610947969048,261155133526676654541414426,222466703393909317098971164,20203587747834646347409919605284893,2535592586410672580881959854113,3763492480381408725489834434594,3723877189608053051911195861028,35273525729731649314857,36602664199304428953644,301058836456188616423284781,85080896432393560500852723380489986097,3296931828932976697,3763491271455481086042254516284,37634781048553328582718,2387036148129485328603557601343,5709671416650001142816093063617878130422620224,3050435381382074904257051631681,2515764992124333313368958771266,1842250647316016467262979252292,217632328424945755207802950,3763492480381156539303864475719,2060145022143431281212756729928,295005647150023188899536971,44214974365898902536844484252674918008472383725645,2535609513438380704522493206606,2387032521352044518912463151183,2416735833167915194939288625232,4288379048182855850182652731473,2297896000754165316753297776722,308303093242002159461769300,309521760131583148199026775,4120019202840080170391631831137,3050406367162404153156858978402,1355848464654430051047785915155533694574692,24015403015424706445376282373136485,3050387024349290319090063155304,262368634679266714182951017,309521760131563356989202539,3367345621852282959114673987692,36306507388855183974510,19554233678300153756698561294377071,25962742157029450015565003040399472,2416724952687964710671736807539,2436557382677474330519436206196,170161387176995471460843857212715376759,20771653705702918777550617446260861,302264220284781517201023102,244588336937372382973137612716209873038,11419337388781563821478942234487492969943081115,46773092951078822630537480711503114503351440515231,37488107906035924115620,2466258269556624620181180457126,165508034338018910469621855349207015595,309522350373304133230174380,302267762492004611255804077,285334240503053958726721711,35049241881443712377145271124762800,275661653210286653181665458,25533266393684369481911,2228552016921805903403476590777,256318840042486368486105274,3179132788434969867679572074686,295005647204103770776641727,295010370201167567222087872,74445774203715786664649797383481401540,36749301299813494137030,257528356446190115056558283,33797732162838648168656,2505882025615091113713096007895,745385576194940383405553730415203624406406491570774233,297422908529501671079780570,696978712887878944851374525505055321366747,3723878398533602450560311927009,281709381649664939238498531,149555675508627120747522684244203806950,3169321147220955402031869731048,33832128924828120125821589575049449,277153205839998114361271109541877129450,277153205770623905612335743204943077611,3169263123504034417097611059437,2535602259293131190783443771633,33060384707474399076595,2268149173217337386396398395638,243021246520722781740605688,34481304688683962324103680413311225,3050424500459348492647939055869,33797822254624552362239,276871759909884328860098816,37634654943364911505665,2525699947904559654834551890178,3882326258719940343936451813636,35422018535405181608198,3050406367162404153155515982087,2297888753102746234897924628744,33945143977044304175369,37488324131594596032783,2307798318193863399417258516752,680645826161727554313344410589044968661265,224887211706512557116891410,281713661888837758700298516,35421856282648058962197,37783417916627104866582,37783417958408547639575,2525689065948707451321907487001,37783526058003408855322,1842250645987760821963344126235,19960278086147424687370381167501596,276876482798848542256013597,295004614078322860752019742,20041358196073485920746257659011359,297430878387744801109090592,1238086335986419210539542815009,459410555597586292834476322,372357417537512892522471715,291385954105702490733388070,2535609513881102575493447622951,309522645521233511772430632,259946208121428378947199275,279289021235282238562312492,308311652477198167364378927,291384329711228145885454642,20771653702080126121739595567407415,454574999820965605759787320,10385831803403870950976639739404601,3525804362961725590651708678458,156867484299491730020446563746992431419,1238086335987229865071686885692,3525793483957514632296224039229,170161873845860643408418237346280710465,4129922732009214690340228735298,3783298311641415384663353434435,165508034338067274143630648008098259268,2812711000024906160493820420421,9817805478959668766838805465538886,10304553583165017636569135665094983,23122858178429835316226752189702472,19797969280835568923860868998013257,10142403270453049909069244167627082,33831970449157917228006705197621579,1312287004208619690570959212860249768141132,10304702164991478743359784409112909,33832327020622881016240913838645582,1263270388498007776488519175250531074253135,10385831800987052239343518724268368,10385831800987052239343518724792657,15091123008167146522075523541246290,9087618921352024811390322480587091,10304702164991035931339861804753236,85080409585220290722954977637754511701,19960169089388443691848181800870230,84415876746671973370733302711711670615,85080409535713575534448336886492701016,249923746626636680276808656936198349145,85080734143368688774363780433075675482,252578308395567443210233831802985685339,80427868191265308566993721445680718173,85080734143412215417198796830121140574,308303093241982365568115039,84416120006802767036113277992681087328,11419337390111684441408814927632521096876335457,67131287827721168169719828957738574178,1747775317402065271117677877687680408789347,696978712887878944851374525505055320842596,696981374102783355927101626057038639702373,2227044420476902056935878351458190743511398,5575801602602520441315007444661238847437480295,1248182324174529051580930222212465619796093981994131817,305890702577699229794443626,15091925293665401209729322420347245,307094610071945784262992238,1383031172218699622472714886111614643118451,691534197289090749127813928426111381807478,37045548195469024043384,5709671416650406791040807536877809832194744697,152215024054979787018675018395794874748,10884048715314325628377512897066519470498718077,85077488393296385530404268844738584959,691534197289090745501036469582223857688960,2436534410725430145565474988417,152367255374054307590207914121640978149123480035714,1677068371670753600593998911891938563760521,2535602256193681858647042826634,372373503224470152516608395,2535602256193645803446979043724,308312981777799533271425435,2535609513881102575485661979036,1881890118967272017599482241437,2060180080992452322434877006239,84415146312492507355898273542662562211,31073919309692027308583129391079844,1743228743095197694121862144422,37488324114002409988523,309521759915375181981065644,224885586339236509943505325,461847149182795861154800047,84415795537755828520043403888373801394,2416730997464690779602815689139,1355827192300503030087043259396666790060468,2268180609716298327384800436661,149553241451103955543772038009899000246,35420847467519326855608,37191878787283049947578,307104350925728376260305340,224884996043419551752692157,17769233063446769765785000396792254,272038565226472660842095039,249914336579042638434544783683321864640,10304702164991035156725125017772481,149553241451103955543772038009899000258,170161711725256064053231139056433045955,305894244640800547561447877,19797890041790804217986280237179336,290169648056909019190174154,224885882910287967639085516,34536502762275232358861,35420883443539787686354,2436488466673623688094765654483,1350389322679107626046644106750268573065691,1822460533715320677875035840988,156867889997223168094324783572460577246,296213834703536110908842464,307102431707838943609037283,1328615239042711351141044206864313817571814,2535607095586795531661597352423,281711742868965957671133672,144236329477869022768143103281522876906,2525695107773648283055474549227,2525695110135119790055116448236,3783299521305050719057461846510,1842265156787323341012868407791,2535609513438380704520614158832,285340734711847580704874993,299849025319003227543577074,1306833179064220114429902127707914011222517,3763488851832612035582506213879,64474454409112587928727811650118033913,309522645611292308568744442,3763492480381246611295070233083,26566410217580742484477,276871169560024181851693566,309522645665377289028510207]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1763243384027944586633680809761676211763055850134833280562478028587811201579958419882022639964820858580051310527849720365452045642617565745325330792040632113964310369649514960035889099814383131001522537704369533434071482369986801123761042260590764799979798617614675715279991621670303564544852979697662752644749458110075087644790900683767050388300395649031743313343309430465456603887102716280756133567305708665094547607543070320326098040963868579066791800101607604543214789015014372333733420882784368366801490804815319946627183656919216274449048410064775773938955413100047573407905921628410322597045494273475785839248494544250670473996959993998225062524142293168283325210198197651088048368780043973193402832053211195283467680047552854695688258676378332402882506480040537825868048125668038354758532503849286420271995607408117004869294807896107286970278584372660679171418958783366228728176337477743948820784053809643251328914183196033569566054176481623996274783538500026229605584219870484094990732183024901335523551789639371721071231029216837006995066956851074866113052657804461552405643451316525133690231738305987921491190041190424855168267380437156146633889785104096848793431184213459610839801405862864495690747243592600369580707927234741060950178768202874711718147533040742377431426921863271002648438029143524544920369135166836004584308184415652686862492171664907521664792629891176576946539318677085523001027350645495369009962819545359020567016080807153123239371135767388790460365901250947730001358584633622043570801726061923570499783054336702363691137810816738247403282382921006562674491847684756220320714300658994795924082028050329846218719865186986945034821995747620875932832341075697089209229766241210941347602587406890639595640185055052669421897090596977355369325337846224319456160736662862817416293430453863321857437438362249595044629309627449985125933848607978431580657065524443137361259121227644713442110003248331996450146469519087094340987844104134592308084216725022854047237200549996451766212353891004215321714486398169349757129394550012032198132247321527729658465986013474769959902125411586851434883945813244906909687417957625832172881915028698653866901338293547525219048634950206017325573396313910680925338259551385514432111092278547277407878870509173212572901239502515325996420934944655321923737911434290924349082012122145976226562691377627401311088051849225696519677331595754825891689952802568679493847692996094440450184597008026565988391762701907713435619675405877131028544980758489329684669946616416207789428955123722655825724165451963918930925319029514433828399825456091218211153917560546439749967882110257424303085346591930017654126184623223898906593399842656735768159415649856035286884013099289262707568408003926017611228754211523650746346214523948954327447298485388669483476934653940668128594148274755218182576850204590109706865802001678311311818530362317440027149216057750192268321203904024216066921380169675378290981013559169758041988003421833845582248310166540280544701246679190668648075640398770433299652815450520473638161511408390260877577757960951799367293122639852093072220272603887986350106615233267148863075016046572384066544091023548884351569273396524105783036954645306141081514277021359711787327395649399750593863712066563753200079123910096480599040187763063834366313509118632572614857685392947998173189014826225607375488033584349070631549658480981604893775248511810883162379036946024141560786580327564065708781533347640089634853319148199155861148627030872377194196453408636959292994704938402191762286261220402230810236914935245937157630009342949865835928712123187600733796043450525791645375366992536109391506593402363619523919423123336139086906518018872971923712480285126908816023956538059130727134914751248016686027385132106506011915753583912984805679225151693505108106361999280467810563666634684911643080034431036538831609837781630714131887701787907147267233358050741533479834738291036800462)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [309522645737445878182715904,305885979580635433348997633,165508034357877941549655576294008365570,631635859755516942799583328910709858902531,2386996251363792715008245801476,309522645737434879845343749,275666375576769522827928071,37488252021223999971852,25680894486230087541265,28558900518836120726630953609339410,3179155757435102593695609922068,5709649626614249296138148410325377285687845398,35420883496316345819677,20203696714369596246749858442813985,308312981777786339131892258,291385954105731089848115749,2139381647728746745968543932967,309522645665377289028510248,2535609513290770771524779254313,170161387176995471461114108379293098540,10526975426698636443575660514470868822917980719,309521760077484977357627952,2535609513881156653874959262260,170161387157173929478655283160816624182,5709682301697571530745411503067556399972753976,696982702843971547809843369277776825295419,85080896432393562271902303833058976318,165507790523248666357857033138774811199,297422760703314519340655169,2466199027616472814692344635970,18498547963760391418614599689314884,304684285785520993186751045,279289021235262444668559943,3050424501049698372592063324745,2436547711122496689609221284426,309522350085040771729629772,2505894113544869485106006139470,74445774203719413442108641271005520463,301050276284162521898820176,2535607095586705494845100040785,1393966071762502398335646916939894841221720,279811905220486822755186775288039219802,309522350535453511024812635,2466257056055832344490480378461,2466253429278373500602956259934,309522350427382525747667556,309521760167611957567562342,309522645521213707139392103,3723878398533368230394339828328,3763488853161210035821708485227,4278471909355921905637561999981,309522350535468915193946734,20771653702076141534879512035926640,2535602259293131190792571593329,309522350283243142510420594,276871169560024183193870963,162184639830051325739460424228714717812,1339506268869336164607758807001943991198325,165507790830266261090576268086577275512,24015492190628864643013307981308538,37340732067864687485564,2525699946428766116524559082110,303468423071263969151591051,2387032521352044518913269244557,224886766930857227354808974,1747775317402283200554601264791981019767443,309521759915375181712630421,224886916450593578097123991,30587141479201287769025665852940952,291385953727318742602654362,307093872184388361979372188,3050406367162404153156858847901,301050571432061099081245347,1355808582865083974993884926109907209233060,301049538324314381729178277,85080409377227021309897257387905950379,29856974723800339592247008747102896,224881454268557395223290545,691534197289090745501036469582223857590963,224885881487146087342908118,6228618671845336080037559558328841895100305463722822771468,37364448442099018359768814485372097620116359955049665622385422,1393966071762264643729371388591170651071248,760343677490410591059447283066711561273924523886813970,3723878398533872686337485447957,309522645737417289002296086,1328619227943643253091625011587563749450521,37340732028266162758426,556773668084388171457607355426362880402625533940278159,1393966072005861580053508332491287100728217,20528175646692177869983900900336577,165508034338052766886221319868325372867,2080038451905889860620657827628615904207814,3525789855851890215112350802889,8296454392569846322438248365644661419361379276,51428221676680635699022343781769970945388610374916382246478797,34683914569881133917134,33183864269119844028473760716891089,1812555803146926324958976582610,3783299521305122741461758976980,17039772999334722879350224727990971728993461205,3050356800613450073412544406486,15701080468230212646199895975885553685433951191,295010370147117773816505305,9220049947518342364630779733300458028390246252816864781274,2535592586705838537842411217883,1393962748530174421389472003184335760139236,3451289536270885418642144214282418544783216007819215084298855787701230,3451243456116576084149573790821549036961088721729227228615382561760247,23192981554541248747200627640097273016661643668497142738911767360951293401122236310527]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 11637555196416667132063848422592841554813997636973129704776792075122802385398513479575516794021943070938078087398086854216436419595544434637340564540140255010170542649728171095826434570266514258788994884143105474167928660402558553126677357032809843524748577358343386748795182459467155073438932756806525807059456264306449686672341512566505305079713917373265966453612781372335612301683845368588087408523481269987383100666690297748630701494060595068180358553968953931713813576525031191558027072229367325886387938807857075942262815475709834854558378135646176791139918124253080678969411997346910112791288967150150328538006639429722942695299840320809654006658520203007886602012275216883109538210269894448665239631437419489172018627207291883957964656823241652639679616807150521883422860318625332457536590348134249098188027394402288625206542131560951923475111248051055658443339611818059287372554721010182648791404321352549997839579725871474662464292363964770114626109171418525232468815284137493059340049266948677031334764784919552628931506002225277458066882136998209561199486995316250642264751503661953278255606459765556354925236641209943084410939373772490563229256344563255854891590550191244458591002906551241714640364402854331147591952438516298772943720495157710089848518997825920975670273330228131327573697997552974839909701119218611872923628758776641573208364905503522655592638955521136742031298484661356805815571964564054211677572814820779588743250893936854447778280991737803956422383608445700008376068726909203331790630310902456343650094639975560969571455523101444411329951412530062485680102970510171636667597306250923450761642347010561418986804678839689052140251084808478383618000561827303083143878380807199644647319630120132083976981879826338740913172540582003720804993835645104641691016496608962608671441229568179649661328350348419670105384197715793791884649482750117316200878216466593440310813159114484837706509006687969989270042180860128830735899992895698771145676927649352306481039398461138338308680415216705441184489420520817943286444979345411655618776064957994251241169407570648852589850616508186427475684831928585870494714122942192561424197379666937166147109291484003311544781238880496074079085603315808084525295994388578588266754351012835111529938183469020140162175217764170178449957436807438996494377348837646535507016206270459323278551394397645870978658147071934269807695161295790940489115861698474698082598397427017099891556172641943786304022221802161575552071952044520059007241956569004586261289272638335266098924794327424102536620581252178634867914411696939512633330313338269461308563251955090150580417409746250133101635780556883851672306045219778844320286886764682889032770437816099615149632930041055543497273849057492765236234572027929481769881508113279334699107596892740417151588407061282358559516755943078714162392118255969686626314093345142732546676929847848629313166517581105753052427670389273543991452757880033336374271230165327432534995384633373381766960083413153071994447839948034280138523731321696389874861682896845424001330780446777642621817630092736453523778124202415934205250809785770863868056585228823964152449086678620088853960848556965365963163055290950097626733685953419509743326914753320104979734374971267819340227478876750345519514284)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [61871675757944035598940791890375464399491010576289643125482550,307088411101245885639861310,270822702007711306288637080,86238766766026794645038984065577811739310039049373,1377619889185985844709109961325630331888913,26043881727983903277318524911265062,75530649170070259803523571562201134961663438122699112545658155,3723878398533530359980925166996,30505942506474107692912768907486614,1377619889186025468461773650411460501513624,34831578539474889778585,20528175646692177383432405907219866,146896732600570261931059134124626912667,20365847024664450312924813856679334,2436495720228649482054496200103,168167138960651728249619930630592472489,1012748121562419363268428543039043153307050,3892308352275585684643925599659,3852694271018453515847153624492,4040861164074389980213006902701,3922018920302993473822690977198,4011150603131540853615427921327,3892308359360144347225111995824,4050764677304114359831013500337,3931922433532717853440697574834,32129178998750523526055038532625843,4561086897619277839135546500309010000702277695709523420597,67965401981048390937135928958724199584247893403063,33102734679070388049969614834967992,67965401937489588216912665776184914914785712350649,31885790102850254518607882222478778,1012750780342929491594304355894836433397179,33183864288462657484598990573086140,67965223471625010464847424371001997835311239079358,123627291226918528204865446931775038911,1012750781316604006905566364672278699124160,18243947944386998034298287286977264599871727041,75530649170071722375776359697004357149160299915431333561836997,8296557851038435570395226319456631559716808134,1248213747842606581256702051214479729525531082869646791,2387033736918908172859996251592,295009779797226828402894282,84415795379334564111387180996718667211,8296568741402431440926244781330535959532611021,302266581756288501005002190,295012731564438624505472463,20528215261982803525615111791060432,56377825827973983315409,766340220938481035487954247682966443671298026169607638,156867889700095795934810904444203836887,86239034462082792659050544543152989004917276222936,299840317266700586930939354,218841106670827722264290780,3525799527258447132141183706589,227304768017763045266859488,26043881727983313431868128942269928,92450862609896918392962999711678876078141303760362,308303093241988962637882859,2476177510334664025948669978092,10526975426699285480681767704523314325322802672,2337514919485463383940321650161,33102090922442304257551995165156850,696978713618313113437352023805950757348857,309522645737434884140312058,51428270755450792017894312751232852870216894851130060534883836,20771713137712515892311078043526654,3733767407458171298329756575231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2507590270659942467102199530208073164090507720114243011971308018936607013631232597192806501983510088330670284681132351276044566125028491071605149979288113029864285546208939085427361216871524596888656563031536358276705949102453187411396744765754984979095257772327968835886088080528018283748009532866647695256103036157890996946403163265489011784834724669255527149014806297952942589194126476782599586828674589192313336481710620592911843407213090056485049321813038335966781503015235606558690489225139075527717871035440401912842322068321800553688861405608040014532192037082464879018262809515699086607045007628995252948436469064137010233065718180466354668375570113253526233386002666693977441351839465900050254201507462773305989291627201165801041128035398216209876141507507917277577473780226977983076580471478986523387252583792576402326588165742696376811693335867025989036826310303192845182438625573053344952073650853073272008981893785557417857045938758509121715185704846668974358639523645354157049275387191791804597650278881660401981044539293657998407342084936943895956136195068782856513663499241177791735620595790124737558697404338965386205784696732235389450740173898796566157094853896286303467575077740318128866123474772465611569299664437866299692913525982488283389588887273468457785557117464726684447234710715599098763245948744589065731814140187832788437871002082572686438235339836234387236298523058635678757193477708831370534159692054992420082586850324588990190767576876608559895300143148937047469039228679297262423223536600785495850534866407989358788383907601193142120374999153649018617702105863117745885933914034463801104153101419397854455103800418337996641819904467766878163327144850491368901727677820815935566895028800414676666472261081378398169752334221395318219585817725789619846456637812671188392141843910312554122312583484750172749380610229220316669182831246622279352753032267733312243302141031824918039112413736084034589258774040992382671788823261685024750449770165993416264832652972742606825689046397837567016793580337687011141409514238031033211032715053651389772918020646946945817700882684699428997991023930076051591107126334369502162380807283474576917164031865059006200434030173690456357780403028049977865733787032066890074192721779292523289560337067756104275494116162679613132492928878865018895824399917257496940154877831881689837721496686632258017490751851216227693276968386223028797461251469816625435037764062786397868013046022394287436425136754104889641538962983669222969952405624198513560732403435564821064739608875371176562539241833416152767033976449228358661951448830573699992376347849685363706411483303810176077374326147995379890322998671352438356072854258875055784815193393765495148661693254369507508565204017063772136855589078053327033393855888906403680687311304223142530983604871229940356075592487059954164296584394803797934468257573700013987787225987074797055819672523720391512422953430989532627566322026588041953761886572985502407665704679629175785406845711839370832416842057160899102470138586954114846161531615343674953089865440855618111054536326634697537880573664576696)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [64482950115789702506704360850349512051187555879468321132979780,2525695102903041231291102733893,152372072667166681475007561504027795311918779606601,8296536068313599910259693291662879780931577420,696978715322273227601225777172449145661005,25962752096824622490822376517248592,18243686607528634410282561331613447333121042081,85080409585215458709097398054878619320,271842215825228671675274029296332777209,6228783314758051631448237489266365284407056313247235647291,19878583880573357099700322149082945,2436557382677474330519436306242,86236982695515229826931159912456287638365459523399,147559724005689592178136587148740863818,33059159596418252842848,2466273990020326920764349261757,8296568749378773010920468257842807182115153854,19960198792695831695346800077252543,1822460534305670535827316451264,2466271563903627561578576095193,2386991416988733892787251750875,6277859089928215059569939836813606984341122711540324018151,1388493634910905327810202180315613966968818,75530649170070260651044458539456020789447567832671724530444275,1822468994720084232015351916533,1012746790062456944364157647642601371871223,6253219418252694230241315218816823195481514341465935652863]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 5449229612387158656285613821215218599160616036749403066984046388352178275463787439907529909662012542012775429253293981035825826593547576216818319864430324891487525652452252370163275309924952628528045040885292555286836496254831361961297774492237007535066845129046976479617026538417595353448888335370943130644104570821321386804521924580757359691742980135101313692810260992470025292241393993603775577426006180948848627027298627775157259074096164515057534163135523351445317560750596010342532703531286747047582231846345252157684286954860774253465003096582072101166326455074406971065688271556061948362004164069513198480275008197240492713009513254528637602130207188469256541865953015592194663569978139324515584650433892838140010149313229585240795611430928366601914023586621568287569327969792906111870186519817260351124022886047597142596937512542007366991753253331895809233769758447477446469629600915500650055434445204164493848348184341016005698352771111015830430128520156235923834360864517933266875889648684382472458613289315794177991108507308602122745683802673161806222582368745270809559462774128619958849933489081603655834219069984834144350688814903002593934146138077889516260318990968764778863378033642626980565497791273090014816904981021223015093962479485643455756492408587475391975885024781527215244610773495814431778541324550691923311796575705042326439747615739660294108817085389154390664189847231551925477300484953668267060239213193668702208074561752452845971738698733782130454801135092166855939412571357763133703874996672100393444440956674024341557647255988967310697460855100230410999615733215618961449215353016965929383986450306601936189417682345258628035819809476944831488694846493599005394586051359297273037171332747293774269893361865498714005263473820197225711517777147689921198259800017196582331427114098568528822949219498256138082577368105165234034451444849163568968756979055752914474879840075472232250931189256023359877248448268680623858833528011722984230017961677273418714030850169644424349584033325780125030697689205357815097278233208675886609060462799476327070213262064009090551303748894760888647246375614993211270329302470192132261022063426097251952173720513981772608805115854928414529679770914593655630616434936907660172961772528273179695584690073434716863592410588872352535496455311667296767550050944121131175691600146199500709349937512225521285806157404244397028296334490268096923513207601193605567021080937681640727865715854363113879916723990592495095460854352934618830683312092447867202213787623057279823908776365323372934709636975476169678543028479062753297901198451365875135217928033107058578156850968625481582790686006646586568920918985191161410254221803214658115516245889067379295158578642574130178094675126705657060735244762527548074093425500416242710840483084213583333365341167305456366163173323013689021240054164888501795508127610701201999459426945386081472615012222032728626463171011809023030838268549349788278)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1388493634910905326601866836668524074444807,275662537807307869108643848,4040782583748739252703300102154,7871453868997840170675290913388886628537157745918697744401,10385792160306032874743317551556627,2535592586410618531096072562708,309522645683327902709426197,32210308575502828848766356556032025,2535609513881012426525422102556,1822468996195931855299094816797,1312271049334613003243416990611787642382367,25962128096456822802567497016453154,84415876746691316183847136778507495461,4090442841961538353041260881958,309522645737393088470427687,82217763973543557604126243277251742493983307114539,2129479336930903436314551298093,27156904261108635740209,365111831775401148487542835,31879288760580645824565,309522350427382523064330295,170161873984536520044035408511364835388,296219591114641966700996670,1285058431381535308082380014119055580276799,309522645611279106643568704,37192960000856573126722,37193104151254522701892,1851221156783989188807646457891859437594695,156867484299491730610544173940651927624,308310915688428876219197523,25962752079892577376412467714369620,302264663042668083249227861,8296557859014696159317139563468283978646235222,224869795854245222117451863,85080734133488140559410610212701120610,90621398388192925015733754150097896713146044688487,1012802627618532856479101710068641123084397,1792741509553738363145053382771,309521760167576760308508797,7552694813671048598139457036345035968945829864737593239687,33102734679071863861594887078881416,696981374102753636903678039636835883821193,3179184781838457049551477844106,123633052065135346431948514974839089292,85080733895756500629881883407323932820,297428959638095574791596188,37635645818847963883682,2525622567353522031560629037229,27452052210247781722287,1388501610278880027632557198586868961978549,2228560480287986919146734954679,37193103907133142902973,3763492480381408787072150284478,8296791975941025779741781963869213765118372033,3763492480381246578311063054531,257527913670236370182449348,85080734143412216745436372754591000776,301050571432067696150816969,696967412583883564673603673563082477545674,17530454766464538534907929782793255778792679726,304684727642469888578890033,85080734133499023252970383310096312630,3451292825271327406944672009404638675608540604975671923996363053607297,1034582026787847104762750624130248323443078,475120244689819433395431815,1393966071680748764393665867631864338786700,170161873984513550453480762545056590225,1012750780829875698856381595825367856130451,69429624652344669026159698788033314240032203942295,301058541092115064814184856,10385831793732464303987615941831065,10348798153470965675409767455851543952694782364,742390228232353424533020538482003634153238126843996574,30830530399284500387288126004832674,156867727846897155285619790820482558371,36749301304219057400228,307092691448610669678832039,307092691448566669349497257,209168962190062738281343402,86238811236810210734102168829737168111337410046396,231611567839718433508978456711086042823702994174060584810658044141414761900507,20203617472902699031936261636827614,696981371100481597020858298937996871641573,1897354726295091183439644110333738877737312180983303525035179942731178843082336762,224869795854245222117452283,34015257284874463805332340816091323131789812948505050938255890748126702079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 319634618229027048428639013570322732827354165502728665629655875322425321330296269566689464516378075009576953048539732895479587871960657553701392356364085514852553580300495060779302889929090238192567548362869223841813303242523013691302421600651773878162936751525765840756978416876697311362958835557214756510743241031835525740280600091784753781396887221065168365715819119588681671301835013382500228220025108808973358923745362137273539026673320855497201537608718582035550588049616729156573472936825019968063950073127849156613293919875471845834123628773051909041501689262364806771470127276803763790487639407453378270665274933384916937753037060543466882080654690448597103431928780585412014304816237562380567610788476257017344599435536051717500606367115984557625198533672367118819458740865706805513458569529369100800239349288868859536647947815881331547749063148064998689224187703017989918990336369512411422949438865291794887117654123192993174189676025323824080840828344089059283216985099416809653018419765320251337080048229562832229013730138388888254723847514712436995807631260200766139399036548223046137562707902346460296475052339003452851650793786935665133327792304869331564655494146402763494252710485532046475591563600564260571993818418260338582410689482610544377496917060445761682941185324721394477517013021642040004969916430069692602535970796905864858994902643608139536789137398062334352773476505460648280213912020800446118043668692636567383160771673564317865144507866218055933696866902176068800404604919088481412102103495305181703392197191351907198606328916904133812041013661889943393993897300439209769202285604553464948058292570099460637512109959170230034572930605648276770142442960333144555788730207953221880575322437839738041409014756798028544224690213511715625267932728707124892234415035138935327360190686337153181065620007127684956522107718716423380606334827614338929295935455724066620336152457172308786163985728133365692045550602925755958309431373889813092355833601112787835435472317299674832905132948673903796485924830818648173876380363267796031203351528628751071392901527219253805386139746337980421351783189588375129694311848230888794263208557988842807057697804148486637590655772927622127447568382424885857798700677990612986899734857388926816091810123611417806952561649157813643968092069251973974247491802282400508750460478073574446504068177064098480106009403634286983755660650306262119413647969887155756325332716895583767811857513882324855873120525400806925740646885193211831444477343186084756826612690058158245510284522134405485574537457748159876636086597000808898901216427058111190402619656102576285517927897435665381761560361901149110872546322456041160164399969802143909675922398906541243112647920149726918994933561180249308449186852695648363116232153418431194887259365146724296200790564484848970664477841600283623563635702621073535050227585560051485240239643611469185078430893090837527283223994883099071911669402943205061715619065993632176822893229517967809924435013060438453806033873929016999517065134564846105975441273718917620252186443874244173984016831225314639533867538056992368292667046805206974034482270875413800501402071607432700238197567341069097145449474337736846947869388303366062297390727023285722114877504862810472197354874102488080496580380113)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [92813650844189279393039281400057764958168001980990,921959816122003175238650443060944944541515294973012549,170161386582711716612070689331920841420,696981372966463282975253967034955984939728,10304672454430092307594128318245587,297422908529473087269972833,421297380602834433336233235308506733491101626344279994964290317154,31436548934595548851044,4561089899910354545105935049049893383060607338199877954421,11419326497752872526299352690492658953479859072,10526964531016592735336166520665648224140077954,28272977352877908744125421575360789967779043624191786593623329520832293783,721434484775164745230002183453708497895305502458194841,15543189203359076480629621621310801081908473296489772604012163299588533354067930131408,30992789678531565876379096182631377,1897362867926365682234634854718484335771106267890383733794522432941479972618120154,1252388663510514533677377944755733851352028,1252380688142539816928142828324632563362782,1043085770981902709666728200335471852650501509915688743711725335862348431151459402348388690941,10750244230830131814453429592559504282653699071]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 16766496263397311184327461887526799000388861752527537898999151515726770916748437300801222082317671899330873265351977654016421303324313597409456676058499436410894854484440955589963331243324602346252147837992876919093015150903737986401294641379344339437299605661278464634473864274884302383986091163656771139736351171648266370430479498347578251637973746382952314444095941997642813421523072706625037636036632467882512614092477880578717294726120292811857762729691601942419178971526617202473152701925260473668640231209244635365766373878267923123435754910241077387893798342230272057831288271909623301947167426208109283353388216205010822803319789030804617629211198115994796823536848033183465837037259832394889843923843338126694345961560027742549597304026736681742284331842094944832956182591350122708196161846775156698060826242572842797826874091573315759557601359553973482514886371251818063629363227397081096587508725712383512301195671403302179215778559384589697286358846730217361148479094109971226220582785391520217042137692031046697059533570798789575209469190402879260669062545602668450178696794502614619158886318750307777528544101971266651336447958127332442667358302841876279797877648211239251216261357665094034611577076276509805460262896661412578358291462076134601626609002529375082175960792522285583201233238737025088576082462195227477750311043032914677043450599697517171838326061995551775742176634912255708940946322201504686945834750937266699623368254868874392221840297746689850072608374661053405619418879104476782834340580084710170237724550969892141641210559623116453859264549278848168133774759867075869202928812621003182727200083255764929277742086056948360108908549123264017491087857956872569210371972837902333037278875727841986018868325939534858698971593196215615084224037487117005212891455843928679443099212316291559985237578075251687335628220006362185018618684482813997697890899638026880122816840303052178404232633055253798026756709213033088458710388811599867692678586392912675453958948862640982467272311929816762456507846489004253311140256888044563151144360433738975232323934353572142496823884029104401959086312717003919446934947131294182657947629093800575513908669700102426497781783869800084986129658968453942010112513918977794470262338311903464324844593923615687788898330561768131652100050011065056413123805596242780599962577820035836422309191165833532254952145601873492734033983979199872387345979608235857326557734451492687558205173709405934444946683243179191657595535911676271636471968261704239450587752377059810375995984723729919682334882251762476721696120356318955969367404758511674863557694397235798460435477165843395766943066657838179452038709806829826344955809983983698998827906832048771577631847856076554417785507777587864883190666038258027668914463080611362435487162169371351094279971112570100657516366464948616167198051928402687446451016858702851874197722848205762751167303164302061964110678170407101778273950501373)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [15543189203359076480629621621310783122610799937279004946248712662285834594960030837775,270826833519922070271470608,224886768011729934823009360,307094610071945784262995080,4107678717906168976,275662538653863638815911066,307091953200501355758267548,252573928226992393678359785033706679453,170161387127454900299126250223387356320,2436490884672980910339377474722,20771653640420924788642602968493222,696982703574168036743981425088602657795243,421299188408134224700293220015860617299029463822648000606230031568,160191122354913103394606091627203996997,287133369458513521128449748148562963786,1742414545682505778018293150563763398389069,15543233667524877358101405786378626119934765793720172282277609832308240651567487528274,1742414550712543359723908406505595391978837,41525220010372784425508204862941557127883904096081918960268848850466155887,138856929177716281890664255522628441935003434003824,272039745962226158515563892,3783299521305122723869572935100,15543233667521343610048664071481088573526266790342826259813476229720789617385004608975,3050483742104280368357862976976,2371640028437320826356468433440725337913690735834932967112695570646119716343426549,1140480255590481630351336798481887972073586934232657398,30992789678531565876407682948902391,13084175535511912945621291897596429390890724492620619846955546896463251170964397626195509462117887]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 60492252600323699310042167717471009842007824729989718501627849160355178166480581458089390344160346138983361837151088291612288262119329129948476254132457726101711956161411128354193397212068614128006756626887725483771601903104950914205502720792761006565483977958671038707674903339088831752820534653656656557959879574891669660627450484062450278574464230413037956362755820063363743727875730773006885054288851961829435999729705810263300491225224317725219505055225224990319568819104679610258084194964799207773822855425155277361940711048373991594585009678337121717133139819608626725255639133839799189048129245037226694321953019648151005480937163689789443342072807785186855930464916354566980002181379551095995107677172628428134840898754989687798880831057502559492977697167480587389226925268994760618023297618882593959158018005484057982603758817300708647226301704911091972501908881675619770671986239535270408104093381112244314774841346408970642181407026047604417890078151746062925847102540459456824442738285713494421347337318682527887689904252941135482629940442260131525678430274589181241614031012800133761598232704449906939480507448124126223738033877679718796253154054882466418072857058191991983576513294633793458404114096446310089453786012596398560518680438214154024903696264338205742594985421716094595022898364986345192417848688775360980349474467245347678187961733786517538245554616977487268192186767836869434885737451699643146524665332562419937846060024916133306654983151515782962880619289065479710336644510845819353239103465752820222066030989025987643426704777758594601631986507027743562982434261482126194222556606931762924085375575124267651218639033357073986780627751361168022807955650240684599689435826377523949942289048937287623821984278643811940788008889830407723481022318040766718581245848476536899089193055428839985163446565846007040440635545888532541051005334909931118217892394355635900724633298611527390508359197337265701262518186726430727963947235404206889709133188717596654221762870592336412660097885637120176642976649605930596623130768921001386182588658361237482146628113160116916385508455976117612603815630149172604575385787641526055941966040440096590606730673750578752375404865800439729079818576706709530976140664891103241788904271671277189207029355440827325818019506829158809395126780312321596467667831016909186761566219861138866625385245979581506350639433418993991386933624785381489202749725377235411052052613174045768399997429086626277976290297367290934644941479451144894590785834923217892403003249975710456857462389231654865390315333805071178739727521794280976710688354699929268911677653035540866284858370963299316799285695768078044236729843717094451842464874779655879430502404351592137106925570902901436945063809397199608107514170479877247794611743270838523426124516398186489497393688976007797727343934511428488021369857076423677563602439100092568612891575771461688813993438806618805966985179224188531721016852788395250203926902495720236712272777768288649880)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [23800480629253354501786104723392743867140907540795369535670229203638130386422405049862,61873024713245048848906355461188074196434695017526289709575690,5149968560503773434317778457335020084340223800056388895002082245816011,10323446736941960775830973349515215047749716019809041460954,8296536070307198445673000055500412241913720584,249905167870109046894199469206602002221,92813650795157378939719282520272083078092478656303,696982703574217560394166525173456816287568,5675748404181831794937344985391657504444832477522958500838546544209747,528244327348567204060052409229971397755164878529704218808514719573,3763492480381156550302202998621,1012754769568657303807192774712647340142445,28272734626135515659794717714465098838579530505193324687688795876661931960,1252388664727478945953687752436472310738873,297423793973223808626896826,1897367392159724055794106120860875707836049993740715529662100583497900105984126950,421296576054923469719212015695352141629827192951711004921986559975,4660929027424052425713560461025151652298118375033499107443538138238160869883321014289559249255956498304905215]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1412184556896113057488823619834164192822469471432492726952663578353001687372489709295936709884035403699935494102359442485925982454052285876354661781615245395682529373433658213285593946392036619395292575099241636813597085578140326750750104487435740483697843899126402034584547636862104466075260408053769859777786738924282697403828986681443785753957299298435287440827143572685886381784671493241238327989318342435739222062043378453293285161881603666449904958954705695239545247029027463394507858531263367007795111433593970011438994927078813343028399852997930546474481992667801472104837900967604828702361923978352157831904344823337201847096801884762193152431100972773437976969902868603231799910195499059979454941457773714431577114334908054306363709634854586474536109656861680155717117736064866200004132825220678772565045343685953717856185677285167283156731352054801073117919144210126688963109990310922924099378487690521948096160653161001852117030916045114165816087070695739711795052631919347235336852693944187182011796663250673617358618701741333898241315600450127252595131010229785184060697706156536821492854628658746525601359190043104342045432687265830439131618211888956587168114614417782727592046983235748443374746195475699725355446611180584458647002467760065397249613610717932401361596337272836092307183129134338179499320090127543770742298333212383957013537049561176202141363363981211661666179245444247745093265034574330457744498916003712531345758439169057353053988393502035195527120351599600200718580829879908130900452581902156007540187265514708113465027122033294143083530534617036565653942282321600832465036348361034388224465089062669473272372592978415395983265422866970664293074197864275098702022813157242911645311302468110631992827608173243522627040806641382998471338080593105183287856895980286082286235016272490336788935528770462809120513999104251026268785472442287186627785043981440025825619805735422704021602821567010557154795209933179019356481012029264606917961513243524698625430878832530015591711558117697707922306110902533207904154184547483670395730273354164629653592600399210852901609233678031136928143488793004409742834606167580404459169193216976132195002450630494162716676463897544529638063487099404798304322196109437462169294931409092462415817599392013236088254682980590620558766678220341515618538974392035467608110855062931630163455351662121785558772952461365138366258946316839736088612977978535690651189576963398457331754044761613476288653099145755047814886959515058490584151966661338369770063889799462411411567955606463750138830045701904759598556245533000441813948168177347302491739345613033589843043889353331595870651725691777245448751686814433309829524163324757387959163241522009964508718921410508221004749255575113620300078273197661519588388509339186405043895017473860990896148758825813243607171565137350291046278609562117669677657755070023175433188900504287591925417284)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37364448460065624478158331584046646419110259925127999301562525,556773669422650701972221001680412709949056171641876649,1339504275108472125648408396882977426878784,51427804694204525112208498009686540726289148071115532717011279,811316249388218679654779954792456148889936,37783526016212301492562,2535602251027944918289034850643,4561089899179425211578569774959713434741086482589045436760,170161387127407751896923236530359447897,132937891503785254167906615532627767642,309522645521220304209162587,10036348141301298002449043744367990210196058460,31436512846421143695709,6277859078601577370255442220735049530789929309206846812513,6277859091755092106233568484568213025236476486110239699298,6277859087370587194240859729957158527087627427142442070371,6277859089562839650237214107262685776162051956626340884836,35126762546024131375461,31731696813386354176358,37340155633507915411815,309522350517430324744302952,309522645665370691153441129,305885979580635435764920682,27747164064665387053419,309522645737428272843043180,34831578539479455084909,1238086334215693915647080968558,276877220704646869425500527,19148862829527799074737348799181168,308307963849053923833491825,308310325320560923475390834,20771653705709708188312412492738931,301049538270257989645087092,19148862829527799146794942837109109,221258367852090647583961462,308303093242002159461675383,259946060457416992473526648,291385805793076000358281593,18661936446235444919073611968229754,1257880076069948437562737537403,160191284693422927431311389523707375996,1257898213499882300444222697853,154207811095947004944420293840526455166,162184477422205975481084497907970552191,3723869934872273547237672104320,3169280050826692272139925959041,169494825473496097123114892405352771970,152878501970524879996111185098219270531,10304672454427731124352693495116164,10385792179652536075982462998851973,30832313036568291407490450147160454,10142413177599551355144972179091847,10385851615280202633383372511424904,10304702158946406058651975116927369,10142165521884764038231549381882250,71786750255154611560057517348058444171,67965535654832540461113900920271670290333927944588,84415389889574636852173257515528237453,658855790409771905004532527396740156862862,20771653702081897009168485277577615,2466261898843615314620559733137,18256159475756885799462535100707219,10304662541229959536131512681640340,20771653635584778626143946580767125,556773303958016603730202749742623573446520872662741398,67965223444395108734404672214660689888561863012760,9220049947518342261172310981714005732624931411462294024601,2466237717670549623838492701083,297428516934256595875508636,309522645665370678268047779,3763488853160777663870545047972,309519988901836724865348009,2268149173217337386396398956970,67964866681488546413464343561747187896817065079218,766339856143179671269891498618367105048276596455977396,297428074212398826846368182,5149968548853448087524768800466336656951495453456585930833270789059003,87700669805880241206467034230816869261287519760836,170161873905299895048889648924791222730,29856974733472189105285962174607820,2476177510334555939558418133458,11374735888414805571484568530616849305194803672,93547479476070858538401337347812170748207315104217,309522645665335493895434714,37488107697127641100763,307103759873319880445735389,11062411092178525268574409789712319728727110115,231612230515215739594491215656527968898795762632388407819892479776446055461367,92816416446972624080841707787629988471536816501247]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2536602169224775838512490340508839919828679794398131761522097038047520764186808672967296559908954734148147500892432509083337787361708539948210134829769734621245358575770906108178545356747605519940538365957211611152819509542447512926486341113490069828498709249601421169788083251833554025247015411609765022058694750818751139911640331371726266924134996918532915436426687174461646795157143973313838749317695872543202638682916216876692447966603842931369083259727415220128682807979982504770966981975520198158240855585274526437812308311265340119552751011500062732765181882961046916555577570946004412446815771645479196517395595075293844964398252197410721564510571276989096519819305154215682448115483605843349618488160103824596892086527923779922623229075413358506338247746274581021182952820153516005811699758893910556296085686457927899949065829461734840058921319589624014873281484306127295866144079250096946622994202885458314958507109269103724161241794384921717862566632642606944972277547969806055700500280507043506920057555521137419116016780253133733187083156985929089793898997310941331617748491686130504930205172916416872707921664691587153298016732922409731416727994927676366872328502736266943222455135132412493049289311529313399376749098124467949513010458964852853707919275877231703775914815484849290678605657155964231049889956866972536749595502074559630099330633157377283990134478393745557840795349777795040526059968841622008854239905767449380927443223725873219842287955805064403683512661718548085159571792385862965575936710968470936909133386775010183841460983620049747590211649811543381178905933569490423332179844125596510749158516397245210166328639149478648324309847765934809549851444798628584534354991074988898657069917369992035253195836869105109805280911281241313360246204939021377133989278810142122759163460347337513382291944861269183772848534239066327102029387235282656728297400982031006018407393332794545073969741890076795698328336928378389075907808730360060355884108320034419080270479842047017273506886958173364890862609419633432567457606274503049755644206115441461753268240919629048677671763138499925689497099361344309215041058165069515469921229491198907099121823928192373119762772152622819494140316416654968565076282745095571191992343231001877467878995223055896660359917699746711109371062292803922390004700445727209246442878094725105041181472115834542866555551730415008224054282751656448812450551157564410697864143095134302949325126071333264974782784759544965552495073936191289294402339679971382516937753306424879494728056300129329021869704577628426733273531721366295391103862985779812597631822611456606113353683389692730643485807850063360153027123898666132934003027974369232933166133952499721357639279704810893398445020781959746478984216758061994832359141321147515307229636471011895282056335114177787856185815056488086890128336314918937947366533506707611908164274483170269771304083748048010571912352564859130039920193654977902172665596856763093415082906897712505733966590769283458485642972085895746674411730501143051509438444732994201852797816632861423542136311259998233649380925308850844345841640973809889794139740625240345236689509214904759566731366482424384447859497385593367368320736)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5709671415985387303434368606771769558005461567,8296492514830144825862346626189842268800889471,15091925274318750056230817061155479,10385831787687245000189298854507186,309522350535431527503639221,309522350427358332196893367,276871759891869938404864696,696978714916565619242009948898823781757629,2003742098881518869577642470161910725423806,36749859820935689581256,85080409486188720408187519901994627790,20527660605601787423599606175183625,20528264722759253050260784326456078,6277676489913379300385725818025544517410266585260740064017,80427868191265308566957683848541909780,3723878398533872721526152508182,1393962083347763920039442335304664366265112,308310325320560923475489561,276871759909884330202280730,2515784337299044720041395041051,295005647204103772118823708,309521760131525973862298399,2297893584083135722607916266273,270826834672990930912228130,301049538378357577257628451,11374392853878398524981001363770418398880412461,16227769958958160909168288026407726,149553241461017148740405566335319094069,36159672096968040821559,257528946796050267701949241,2416744297419774144175472292666,36602664190497867608893,85373144688158670230737647015703261541367470354857971115307838,3783299521305122776650426037058,309522645683363088960828228,1306838495002627783661404677102453683696455,309522350157131355680289608,11329998275099088673640116007527498065869878092,309522350517465499452093261,166172810664551530611130819777478341455,37634672962157171815249,222469359995293901565768530,1393966071437676787190444631243605371859795,2297888753102746234881818407764,4561182688091770043567981340734387231628289821946771157852,2228553225847589487036609442653,3783299521304528244314002273118,162184396282631393511863591823067657059,957902526692024721765188888660144026666829157487260517,27451890065298370507622,309522350535479910310228839,20771693319791555400059412228682602,200059199197423565285722829818145583984,37191879022579613086578,301058836564314606005334899,17039446328262478748656704012184616183400805237,2386991415808124235677608489846,305893801810869588326658935,35050153013779239747428864910701432,618747078001227549702270751991284365453087282069013306916630377338,3723878398533872699523302994811,10304702164991035066639934303810428,20771693316163154177372676138283908,3763492480381246631096749011845,156867484299491729282378631419889791879,167502525319324692124102191981284438922,280497946928776286155486091,170160981320802880477821166983538062223,245252951014500257569193465950643172244,276877220794718876200481685,297423793991242609478185878,166173459780901520631125590891297846169,37635879973044040315851,309522645683385077314597841,11419370053894946000209573809131064595073283033,31731822944967077966837,2357267557714295065875093500919,28272990844359930548216099138048135029865822584908422125611674881208628223]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 367828040876355081148766207539165662717085898923374571593891465703893964663550827924083071224857589574212696745106323290643391673748950108997345868109294045094284985758527066544985972323624404954415735484635469829112632419776917016158425520295170520468485725364384590484049683243693101020172837117697047533672206118313848189082463740099452586362108897831910255730672229215875884284700344577766656130798595033658415255253046732925804915050868332181277540350374828524266995881203856451556879486573829842141833553516242076535731215617077197327887591944609920779319245281038180953457439422326649869869955804266312268602423649329936374095620725555292991171951998207016823167621758946777733377902307725691668004344807704163733826362986902465094607270246957405176314608071421268000050957699739135014663827245896580067567080454136323441865366648819673458707610863980346061590526231130412488469706487191386608240480181336682190627642930066535530652850444516855436262827433271006517784192518099036991046866238096638839173117057991963518041672245673410935594886432012876647068411648033575046429994382074489506383998355708000597775572785652293422765429783206366201606931943885925286290725054656800436352985456544675373778871597865370352908427775445657057430542363719074484079992466483434098623333292624836168541101249388521065775012786446167445958711004143659410767985346279870348559573139531931097903665752240886287673142526117676435200355190224631078471109363955540288372333088635092899250034641975718931278172488027897643346455377054087548855597523221731143753947171793041582992069321701575073261955866961391360017043487434920938375222607942485169582307394712678826372633952198516401535766373643270757796617480462988534601955585849827809183745167537167538855243442969957722947677812595926046083840693906131782755801412631752183107564191025260512637599411250853140729118651850683697123730749287541343099900335626618024245978853944201880125879015186903604415672364640963824458911099103613034236574253905197753856650687736953298036398305513237662443653953194224596337495426319380804421514265860948986230481716173178898248263501560565766478582051585227000046792341315844656573353298458211939320224076825020555064285875320719270682695803434420353769692203037446229063380956637708506239028418359566187942593698235110321542254264747652687315099976215069440246324356907154516907069703753813601399358463169883393473801910407964081220707002228282028439908690596383166754366825966103428265078392933465770680752595076970362554812142117900101814386895710061375518775364198540768822089023714891944357852498421183151122291604527517563421348608993986249532438389399249123040985464062880742484292956837149232598766408366410654905416570067670401464426211617745196065892484205477157858808127091901618590691285624318031133656698262440852258345355453168371095845334553540482935717963666554970487301692828678817359095398945631026022191788640414067845680769274182273935492475130510750566261087910030803093532311277317040909964265281537458343353732362715851500426720905959483089995858336552554085887676332700656811206304553365859165904430596463971388207553764950697644725421373)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51428270572848948342421444265392851774578166690169541735756973,164842770877145995005754959290233697456,85080734143383199721626390246577943730,19797969280834093634738913020622003,29856974723799454148540266781783221,10142403264402074392356437288301751,7871453871556360093039554951516620187033552946883341792445,33945342142024709747906,85080409416810878831189195903544276165,19960278077684648027537067030164678,2466271569954772120498770588871,301050276248127125394175176,83086648750900355681845256570205648074,691536856232048340511687632346929394365643,46408252830416905764208795625849718115499338052829,4561089899910354545083338173101740354445745286347286066414,25962752096817538851017276697523439,309522645737428285191501040,4561089899910176030244021234111075870817484407435023299840,67966918464396974585549041878614761449984166966538,10304702164988673973479291074098443,18199477122420457229145540621375076457955276045,76334118192201217156621068732639298297510554466898142430377233,295012731564574960190141715,33832327020622881016240913838126356,14318407026049481629844376046253218470037206360,4327492734243325544125289720076842142421756059582279501257827941266879,28272963838339135792582535289578753830723861853324197846076379646579717592,1889954886767106683503789290243094920470713065663519710012553520981686022185072114,8144371420651036790422990750881107588788350153307702500272147406018998169457039364146795018139135]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1481280840006784824648858161166807466816117971128815714514061644564587807555772167199834707853091376960494336442466110492901276710038989370335946201525800335426678864719836199364024433673811719341639999119326098816860881931150873243295247043017356409687066307856772032016303758862945855456590856851811257316157180402592314167702768631355853624118073368649013374673029858564977745328383993479153156023307617368000291541555445202539447083122323794918027879750653839450389731153441360832232345307022840367152506231270823793792934233589425702025387883283064851972630627565993146483256801023355363710916287360911182414414544187869651225824188954562728393201828883060259503507723014946793107588882059247929610970039308765863998210269204115326354696037844027616041530202960117447115110960422329555453896073197075965354919287105195110532765001210411260220008006853288380603801970715380051312031931900990252587066608315331863292724353727605663719144402833602460989444732841918367610403061833650947964001919476696918425544255733163106144338291966737069525057410908165505216570448845666287510096319857708128912408914161560588120681958363487885881298353711844847162235565887991889514049398620507193052818962940865528468519649154313895338005063049448467655668778673506778182585096717396487369163847616971971839714124139677520248996996838977518923644566804343553447495569666431515184920990863990357848273913969014599795102511819132999166451686234343214672030004600456237241249681815372537475165679717469638959593468168397734885378481000012153031536640606232671039133385840224179278501953753846514059174409031703577786429264982758642485453081983616793528986564595985323019192804955095683415759240971485629902912066750969586377351481198307762572937428182618334440015091260734869951647581004591686155562546621258282877699146561831323728891595232800554027320861831031648207806834025157849555924114773278194449463695207622630432339522946236688883388264190144724212215238815347644308629957198756561560280214471014711248175918698650569212994245082869267365679286659279338390214381459089642481356083513108177624146880107030193921092032185340785144671125043873734127211839325772840755934215335871713362599959340310752301521133798807443327209812128280431618435968498092218349545190129648904203842223566676175051290869475396677102816051526294533473318508530229503873675685587246364206455377278719473497303122927210715039138249890122747501341887179851446462490373002236565074818810846280211081564884669045111680665237276843389597715204546016628341463580816957833896536025447474519627708165002423786755418821355960711299852951582500174242719020714986044438733783769316680600121173812154786414029440992491482203536666052603059505897983940953351491950945128286355267428154097880991343917991483147379947879446491799560300883541070789901207733647455849346691079887326950832362126554212056943616854455402122068)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451241804987245209467278214688106930129959030928326989402081313175063,34156647478486546852604745595631130,37340155626906278737435,2416744297419774144179230389788,6277859087370587194240859729788795041980722932786278610461,721437044320905013861576138937239821005129803644581408,276871021986040802896426531,25962682755250377431154673724077604,123633133204689372086849006515409794597,6277676489913379300376420978636317915031865911193776174630,2525698735879272693659459171887,309522350157142350796568112,6277859089928215059569939836645243499234218217184160560689,51428221532991640633977960181152757703553595150162194468877875,24989077562166415892116873770612276,286549217377170878643975733,304684285785520988619191862,276871464707900745444636215,224886916378535960436422200,224886916306407997654316601,275659882268902548737275450,34535655960183509005883,232139881090491989481666108,290170534095339424681735741,286542871192773378943891006,224886326082681621265659455,224886916306473968351983168,224885145419042892235028033,276871464419600000548746818,276871464491727963330852419,291386101679595676981671492,291378574471227497596204613,224886326190768012322551366,224886326190820788880684615,291378574471240691735737928,286542871084673793747465801,291386101247250112754103882,291386101787682068038563403,6277859078601577370255442220566686045683024814850683352652,6277859091755092106233568484399849540129571991754076239437,6277859089562839650237214107094322291055147462270177424974,224885145418976921537361487,494478110022474897440257621,479971000187099347343783510,160191284693422927431311136632811697751,556773302932040751847600891151002197351352257777055320,286549217611358059267241562,33649887725956128487006,35273525729731376756319,2268131039182451186747995207265,2227044426805053470983677647336091870115426,224869795854245219969971811,35422018535405177452132,8296574176615300349257067983431600377238042213,4050764681289043460507050882664,19148862829527798786462972049241705,3931922433533060162202924398186,34978377824552023930476,20528264722759253050216778359518829,20527660605601787423555600208246382,1306838495002627783660961901197088123172463,11419370053894946000209573809131044775409366641,27451890063097732707954,304684285785520993182594675,696981373859394421340468467144403874494068,93547479535963214221901428612219518388256879556214,152878501970524884423383805984040105593,19797454239743702809986264134235772,25962752094399687247816815367075453,15091123008167146522075523541251710,493269184995608166389331583,473926371881774099594032768,479971000979847245467563649,470299594422930212069914242,484806704258305762166388356,493269185067674557594023557,478762075232299007497549446,475135297773455119973430920,3922018920745913516358771324553,123628346011261584748583131484214081162,3892308362164337709785631602318,15091162627084697228513195717703311,123628021304512022588186175183333799569,15091162641593873603720533023471250,1125494378359194433328157062783902245002389020372383380,123626804241088722685120158351370139287,1012760750120676579840552668140769339422362,137389450483297441321198781715354722310815140722332,4040861166288269535616014562973,1272158990623931143145824179287303115866915468526139042,123627372307034504798983732256141293219,67965491205812573697534512931294530995254523901605,67965535818194665686409142396765006610418067551911,117293802969997526601546309756686080473515557009065,67965535818192005608141722967866904455607621760683,2221615859670465970354680251632694931044012,2525685431496448285460685862576,25680894312502955259570,556784996104952397896482097241898855264055701936780979,4817527259872458867900922518013003183198058166,30586943388243852857990029369292471,1012764738940686863244521381581983546750648,67965535785516258645187557846991060711853175781049,162184639830034396645680959728705975995,1257883702847407281449993221821,123627291207111487281151457354036164287,1137466999638382930136211601776331025327269431433148106,245252951054120384636087392799660193484,137389450483297442862939257310083766615898878785233,28272141500726418308354575214932597901873283371946868023541799434310137600,4314012754481899961489971790307402964457917212946469019953141891479298,2535609512109944928430023751427,301057655846588688633411333,299841054343742018220275462,301049538270257990450394887,295012731564574978445981448,2505855426147610270703927768841,75533640774971599205758961219728206008935925080584282977515275,170161387127454904431232951523829692179,309522645665364093011081003,14317775400157962089911260994062565275748775820,291380788044465580995557275,766338759659872934641825235267686084820346466751920033,3783299521305050683868794795938,24339891873029890508270741239019428,297431321127621364546647974,24339961177118580614623372737951655,309521760167592153471825833,278084522940507660618643370,278084522940507656860546987,278084522940507664913610668,33945864616761186138029,2495965203722267141851079063470,37191878787283050477487,2387027691404330372971764725680,309522645737445873887754161,33797732176031713474482,31879811257309774591923,37783489987423336544180,302267762221753456221337525,2535607093520111595687063140278,276876482852898336198145975,301058836402119036642310072,3644641772358171363414600103865,170161387127412587895421671019688835002,3644649025913053013596536551355,2337507670063300966395765471164,24421288964529243737228144368990141,8296742976610958811689555213168853782216816574,1393962083591578686656628887204007910389695,85080734004695224972493117330371524544,138850952104289473715214283056484196064546126968769,308311653486127635640924100,301058836456188620181387205,2156281645221645785370745254586537459136457,1012760750120676579840552668134172269656010,1383056430065806722856459455547539241908171,2387036148129485328607315802060,2525666087502454565110855284686,229721734231295559160281039,30505942512520507894598563736074192,18199477122420457229152794619392884787775453139,170161873984466402051349854839879055316,67965401872147396128329441780553856649998485075940,137389450483300101724539405138770974957989147228134,680645160330626596670577655255639759173614,67965491205812569884411796883837642166576387995631,67965535807302970839910431999190916799138462873599]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 828681097190054694626153944041917051179470648000123048374919563050266972322562196235871911193078992630992639125011162451365218623108366237943286320333434978893444100911729832489907163809891613948558816467521261200112440704353531113365951450473028762511858462697220564071736475294369837651436422524642925168942134986114393135241641210156183535160989357126056394399728268419344691380474402117852081978191236880844344695969027081192537601060583831476880439710946949415592780470405805051143069636101609854459429051086117239818719475750158155753118153920004542812745692993365088706434670849907375575690832348148400669704681566801149068702288003644847478498674748037090467183835876878502291594052311160080667200603015746064450334729808386461451185274081278283517368072777268772832315764003947701427875428589770023798555319733951856599841013099377766915421034127458787331157619154727390374609162924229771997883402351631637216132857799538099015396657600636008456173071717265889772449052685503755990398558201195169620984193610930954957293541938658986067949694259271817760783872969974406412260182537865157142162469967364141128313669420404334861408595021151447135584998612136574740737257764568574337735982034690621602268765856330640004842143054122945560681238589330614739198084037670422156432771092830988472177279316151283460741361823979736274147482631238620840909105467051918162351924517793369182925163307064766708339777282012914084975230817149986538651803093964219182489273260522877790356680686691190649755717212044401361336486543883607090263182162262211817313892039654323546111967259245242346167526710221042132759783907101863801482001226697902001489518142505812256367241233519125603738058918208119410490822431338074669719453106725212044233161781815351727241002614621418066885989515789029903567433086337458388121966020982996981369922091132154371037586162801898148715469498951307637768311222566055315669604519063730901092875848708385730105984396604415986734104290205702908287815772352328190150219102764873376835220579603121922585117920994090810420870434802795939288660797299368176548932154371765896406794510546092917713744666463967578617783285700863784609105945856024259112761972951062254331282773423291076133884410608579750564823233220996457015208603708239037659408153596087885066668964176790928267050481316402242344517451758324566942329830916292921554788176403816428227121432413202001791133651482088347350037410846827115362044513401089676375110348028704639996437008953656692799497402906274144044910553162447122785898046443641592283867414749457562364688323361495406497020351634416340188974408590626731235365830911869883562562065052820264888781934801604742558986514040252544122402857601955918928661570537023172049225868784252821291461703354823505675866626089763551714426356969532792968741548004471042511710713474751999480593017374895113837245011819660106513035651996916394210265585272165036412384285870314916451306583342618640232311145359872239454164031940763802855322774211919571152861245485099126857094404605749922289227915071017906590878741885435024326826754014127014039697899365959896288765768927777913512571082626578141735998357593092699296513234970193448279255330031637392773693138127485469327317923474037675019482238602917636909563591323307681286617297371401110318214610391070007940158193419829293206660187736767697986038095449142168183660963419011017242847966926157321033964563723274821555156094650412323366315476901011073417652837506194847769836220984338203058371124678133955306583546511880831908864724739256483787480804282886004054426576019545545811829746830041121313652746875094766532371919982276019374794995548169990413)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [8296557859014695723505421203383595072293353472,139216327524519212501093483155913740717747298121762,8296536075625895508647217112513808593727698980,75533640774971233830180816535694433427357728653827750075742256,671442598231360231041407478075843124086313486788051024257169668146,6277676489913379300374426892382207046969455988555341641779,1388515571392111829451031145416529647384631,51426725805370403228667305102395089648794977742423247414900824,28272990826259380466728677388973752393368663657261823744922191825606555813,421296776922179002092996474772173210226027439377986115833554549072,7871453871556538558907457558423385928945413510288666179935,309521759861331986184190339,421287737797594343250134609598805094251234194356362532039896611229,1137466999772209186710606040984872131679008686644279714,696981371100481597020858298937996603210149,7871603566229838636259873312370463664324203442443339348393,20771564503901949682381392315234735,694495722558527798232366162366380016399174890613815730,1043089250301562611805478249681473036591929989389111618509350986165270709716009942815957858772,18580796871654656055546068138867157,15543241081838416969068223954263226150399080615176696804769031500168447409460846803426,41967686837727475965411167757773896995295897648068780513248463596033128944,3833406445578096205735083821325158753867164122051793451774159833939866359999856811303918344625930016771154070764056558077,1285058431381436246282574004270022051609087]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 47115827135084890482784860869645997745559857344674121015576426600962696779031775834856895838383958929136677897882682678296527605017066116102319419290384915429832499012219363373620411289430968247621794979184524705847353222940587571907792575985089991044406010001788572880083837666039327488401146802078542677926585658413176191215232717515023574725635984451657416540582656781500509497130127829979604692926659196262372996391047916502660617506076087636991554491095778618892386748367571079995009928749431644536177486128150678601102950522471526567044215521667388421032720887117277340976969401197562995678861529658997574632268672042306068994086660446666594113270600084383418378077746925357287741751816505598168997411008861225255202990289305732952268059418301583844747941493633980416951258777617896489276025574488085308462512218774708628187364056319628959642816290040782422200210849871792321369291429806255174788632139588055658032421008020115571846359310375232221671338280348221854003017680800857234477448746276920712652131329601355883094729680144717157453770762033197668670248067694099044467301849472774131462690533691429217691849998770562969412444914403661035444006163295067685636493415159058866931140764595057150183922387823110872328901608588977243913282425380677855277263235786577826746969869509074829385491359923467458904052800338167222396892578643834049476482134121383880543978651924074566250294878391297615521046409386362495046595646928133448779810743297955034391002644703599681461099154250835405231482964775749766774352024256406192369382647398431628996881771258598017448555529444089993805409990724513971701177553946754939900045011150059889968355710976681872728135355567794613497145620496588380913956353213775798982750538947085140526119021507453516085220122066168675223843507291220322237883671275849901571140403798457465330618471936942416590535760470037904623093122447365798212618141221331819689863433096233606426448019201458289602342073781212037166123659835294956335384284994208156523172759364543623910061764405683903364348262527794553454336061175679268047271836617552404934159943613567227069996001810378434745387780757072001076145892948064471582583035430465712155498993132799227258249881833636338916365786981715067040220013029163322928870760517428206155962839905448026170805463424176097275458044814304917880690461654454376519915158488463376703338334717392407582270791597985420837383881001925643064229573607491380058707421507096428421116983042968745226551148802569410486117890204612485575807026427444473428702998798749841477941467693190095371749871065428698902760590680315130028345473481907567865208142595832744493332437238875062662609046683114699355980179270640285488518501561528815147243702867915883827122974518903326115538766455038718332765139885497734444109305010213399527769182797819178803725206517163086027679477608801302663817942270348)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676489913379300374426892382213091893918170449007360798,277154422952948685914143639314405407519,10304702164991035156711926851222304,36454369578419421526839,123626479682919774075639802924196051769,35340392484715724484525848906198245084841692014531025245119821166146239294,1897367391938275047287710728225814542063784462906748417831152013478118351839181681,20771693325835151696637212481108852,33832178438796863478068328027962229,1137466999772209190698533456824214276661683013111921526,3783299521305122719464814525304,3451282942601178239618333203971285616552280516130066576045297281809309,309522645683327904588479390,2109677132448445767787086691235,156867484329234935945318383597437926311,33945864616761186139050,2525689066096335495486969789356,289508495234791214977235781179070463186819345407106958714620684647728031742896,309520579377813059704208306,2416735832134789414024431582132,276871464707900769067416502,30587072144882958287814647017290679,2535599838342042629388156320698,36750364191115850890172,1143453310478727458086993761734699958320172224344832958,36454117370226307578815,224886916378535984059202496,20040882775114147333416074172251076,6277676489913379300376420978636317915474623824148103445445,36454369578419421526983,421298785594734325830840924004854205873505106398046186215951842295,1897361053816087997843578363747548640595699267081840595603527408302952923993488383]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 36640704455447184018411628826495330857402138827567484639875398683699358963636065758772302927280811753153853636013964188543661458508757748694587793988137227884787534578895105591205359891605782282567806025408077864100968851982367895142690106915991802798786213772885641195132550169405524136969859353547372863203188175214970420648578781164218354402046311692346289011753896053395773696673894622619045252324169935489807916856287614257690883324056151434875612026782284181243309841951362061792932118250914507661200496347510595670059803556178538116791509496497912952606145238490184836666187477595833149654561250804706152191007217335812500901747583100494063776724869898180041711025374562644058879753161759918267142788759034730173093823361214743516349851215139865044278610684704176996892159352543722814290185750045165482954613617878376605413775287476874240516485031848264406656754230887889227458620096550066663273395559559708653544720981625507175114243690393435652185491658977999224352947288323891654992686974403665002819392545920060269040724002812744986765395812066083631447664072339378641504706768412906513349792074344546435847638544812230798411316451994861738782030050535751521115237719573680243780910742237086809894750676155205661476266878357972039859101935333928618922526620376541920279765990217362611738674263469522182823355524066287491499556605779328532161886249177533764192612454033990921597366779236478704871348264846676180870097605569604852160328017539149470513272933148149241952494844454828673106510231372782640211274307746251482742723600732108701565562163120826253324194697337578419262744248258396967523204757609723690319745911033648361355967930192542939013283612026690886592896547062536563279697376815567506458675355253133036256246970713506766852912871065686954053798824928021621772259727763876086183913869120053460395053893755244795364860843785708504892548512087032416751217725964603452876730718030440897574201211194629562062070777577453007374469524196027188798255319165526338016133463371409071734840999482581027705018458041922938630732585303598948618482655940577996882140367758700053859273584356844339093534168608216274022263269957050774073438546834678871023574484155820021792653926784936723313394837213970569047108832771546473637177897089557952370875461182622073421600740485183236932440682913639752993174069587264205146562480060043248715270063875746803352986412703414789205682912342299490081468061540833660079609834806514298900386190837457972794154484163630352488342661640104399849869839241931758522724970815394691205524329373550796711632581686118543624187677127214093509238448547016464980463400495664594373212621651655627851881465572795333715537656511828558028528484151282881234368571880628646840193170480481443664165887252571592541037537354587088759335845868111646917679040215089593004965551121769418700158394483873071365206474348475581600)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [305893801954967176964029481,9817646992406181995432670258969658,309521760077504773130828991,307100218098457712105700545,6277841114919399109942329073965323480725474434630613220546,34536232493510022741187,2416730997464690779610332052677,224886916306436584956640455,766340221563206829940380081576651560737839001678298318,11419370061872261482381831882782099897664847067,4561089899910354545074697947740223157451825439894578117854,84415795418924466409405199440162372832,1143453310478727458087399479262296557104146354028756194,301058098604442270134254820,305893211515041630182522085,10750222466051739980066223241449927624544304362,27451673804524988513515,84416120086082913803342902408424963309,231605383173950818781525752678433602340303594465115496741438897007414225943790,2436553755900015493228981959919,2466254644403037769317570395377,309522645683385090199993587,85080896392775852466333774888106900727,2971186667128732985179490139385,2505873561068372577633028619515,6277859083351457691580876704728661752010944628732464119037,3644650234838872595242509942017,301056475002731208518745348,625353603457852166323698924381124153639959169046680673824235502854,9318494848278942202388741815980011038450045530250297654537,1125494378359194433327183467499174301114930527538527499,93547479546855573033400578130228191609528267652369,37635411622863194144021,37635807906653909368092,10750244246118282175332815113820620463017901349,162185370066125327062785823307210767657,123626479781961023323524036336449764653,301056917940763958685023535,3179184781838547121542683606321,165508845783011480840794212081480842555,421299187329245390578409814945876931298877435586534281725296262462,301056475002671826032475455,277154422952948692408208216586257218882,170161387176995478250344712990541823300,18823918371300170202654585438747976,301056917670486403828235594,1393962083753946955408824675698277474975056,83313086841075396579956772174366012173967667674450,149556162187424823981973476970396990803,2416686262191166006373967019348,2535592586705766480247299554645,291385511113569370430586198,291386101679666080086048088,170160737931882800068513376808650292576,92816461048457704230114758345766506281751849811302,19148892559436278196886993324817770,278086146560290305817263467,9318494848278942202389406429819447171357968758594423307634,31885790102850254590698466442034547,2693845784153945568554172956021,14318407026049968437385424629192519801647054198,170161873984513550453462717358610922874,3050424504739119251528302050684,27452052210267646147966,20771713137714434317628588924157313,528257788446475393460402586519970270518654055570415576687864102296,14318407036684603828876869458523040495712255388,37635519740046482914717,9220040985592711020607543015008052318542318622874093141415,152213887972631216380808910680021089713,14318407021396939443587215975084964574723227058,20771653691202302502401962594352564,28272963879483379080723932778310207005602835715385440427379759655938702777,20771683422316459934362984196914619,20203548128917686153010368929938877,152369842265941855986971210601508250025752828100039,2139948091609440739123470255706708730887626,162184477570773288781391493674276044236,20771653702081897009164084009844175,2109674713858540388434470321616,459410703171459715525688787,277159128501701800859218592045026164199,1012765404690291702655094918940972173278700,766338757474367236084108538349483747960514838031941101,281713513756401421365624302,17664259237655722273745052472725494648700059120,33751197367694818747144025395969521,231612229760250019967409093755694269649048417052590907656519635012048036576757,24990186837438907637260388366171638,2268133457476974442969879625210,736399897325673497746417975942423053813946746043973119]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 5937591498494668388816016757805305178053915362277027679153370644137083917936013421829222123572260817317308514669205135081124278220109069236329769312576525796826935879619607984245219877366749015639502516996962217136659836850701345457368994606418738258843089809987644263773210594019194344040962101682992229692148617336207579106511456928986341782965498525476878633082572836359823975627565859851059855713822697288730561631273840320010768107301087802316557801776062176408286382412991429864866484291338064534489435614849845521922452524576093148413542346436495137890296219904197573472692608794078542433128111494339037275566678779392583342624439477010331311348018219007509348350904416625356441006503971532789787734201835752426046663503937346457753158268938588796307811833765892600574321734334543607816836754575952329194206029333781611989776535744764875243371671560129043666984589349433471538388822066513191004639251963059413790747185463818868159409694879999830315492293330834242704320288000981918386032565489866965289976962272354541725530928077963082933741097827498764862493311011018605315531138062206141182870655944168713307652584587548912789557937371621263095807675108213250516958693493465248661760899753359391605462149969094044534867133838760208031722730977973445289441793354902560391223583343420267856665671179497060648681478963979832764208100945920328517824033524471356754131237727732963728721202527726225811595550284405081434473787321698254188631748003584854856751734299656525068203274060123395370386578009154153730046899355315734729951144255179609516010145007943864599095460415919885198358361109028468181179389296625942929598649370374544113334071401549526589695568441375290757274375749798427142531674450936079169684174900360140160136427776716338561079161704351234161872943762407946422830824005149760484082995972876078274531321100377590589039947871412928569353323175897859865403173304575701348857574848465231490222594653237955752278864552478489350490029517122078699123967364200435134448329946579547457503559989152436267439174260874085321047954902192420161499083613381731803083489980589370362007370196851537655822524540085280670760981588115751861013003595313305026773893321504823449387971080055525571084549564109387691770413279340072001932528577295935704545512674174447173159423818424720919420687853607511576967751751415214121999222875779862542099912925400497047043393576498154944809303438342217732967105684908066623120589196282574322281868337599031030984760948124786891977006259968540567022939996052108749329382681783028347051229464158923265781189151191084770639568611571604855638889847723463550662177883719616286755225761029902700111954066920106833261171728814696230190548238956705481936716047253733960143315161122035893239390360195160594722854069733216824717326635068777277774928373808984392788159330049337663259284010032671932372991802461517037875587951504609630274285748318683678494543616377437723121869304071673125248908756632682997643257402311073560005176843965470488482058847278382198657032099624248139397187844223210396486491144464837570064031508705805268986219833381512135374075485509211668627033607950542930639922674064051213825413313784930634033261836014796194469218608635203364246734877814525)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [10973213573182724382674960595439295627033132547,231612008904366922669367928773696327535627126161635143018603010214661551046197,256319724116916280369004103,473915451301185078440509000,224885881487146087342915145,3763492480381408793662777605752,1065631270892658224264410212427306666743319160152178302,257528651594060106007658113,36454117244881982013059,139581702939297785411059506744557266308902676151945,20771653638003073131394544841866894,231612229760250019967409063823044476943572341311253536078476984925802789093008,253892851867369735040196538474715627155,28272950399510848336833188863423803816360251677913644938000600543670320795,730416145005420140698551411063281995652951679528484516,170161387176978552846058154231263477413,152369842265941856717296382434556239656734931467944,85080734054212825658410551998684249791,19148862829530012990332546626436802,153831343903270100692572210622858096212349184556746,3723878398533818616749919846092,165503977410436140100875110557945315029,3525934928721257509079558012630,1012763410523779471622858836447225732185815,272039156062743549515218658,252695752310735392380632803,299847992139132936864186084,20771544752475598761963195398438629,20771544757311302040421712097263335,20771524945434970195878797012451048,20771544757314844211622621772332777,286549217034734579242909418,224886326082609053498228459,301056917940702366169644780,301056917166045846866575085,308311357527462354112823022,308311358410192070333251311,308311358338134476295323376,281713809678963120021520113,6277859073851518632077387717425872527689721552972970639090,305893211514971241574121203,224886326190820803376660212,281713514026654782403198709,252695162014925033674981110,272039155990685955477290743,51428123552052613465319431266295485271327086744670859365727992,299847992139194518105276153,288968249265727506011209466,288968249680078462938595067,224886326082681635761635068,170161873845864266643849958122904698621,252692947072462932190707454,2525681811507571393672951709439,20771713111114525105757118049107712,18256010902396004969420202314645249,224881455133263923552763650,20203696699860567391509100359106307,20771713132875779560151253040054020,20771713137705137104585426915376901,19148862808976060141312836447846151,2003706206318029388976677613253520231579401,20771693325828805260029317691031306,1263255766827695813455123735332400299163403,20771693327044076849714678894247692,20771713103855214011225437575659277,2287990064064126699560773697294,20771693296814880791252980658421519,20771713134078359645741539391258384,20771713137711482874642964804353809,709461497986435724245593482333221596481103652680154898,19960188945995473601993537226620691,170161873806250184796367935771898625812,20690345782161990500268675421781781,20771713129249887617084895658852118,169495718355110817908169312556040404761,305893211316812857969819418,766340221563206821964687578399093117353464996958748443,92816460988539429087851021854347160697383918845724,164844069446611613178221938290722389789,133602505511589695784948679987903151902,170160494612300656796809917192545845023,170159439788338684325969447643591884576,162184964348595311136352829652300807969,10527215014066758554410241262470898787081338658,286549217611358073763217187,301056917670486388527415076,281711300147112576219430693,20771683422307752566704254169956134,766340952046351211484106659339263207385730046567989031,2535607090125460321743857860392,170161711735163216163099975303332445995,170161873855775046268831215235362537260,18824344281917986249016218195148589,154205539436351162574620808029862182702,154205539416536866029647496855890050863,170161873746816973651933073543383564080,1225140153967384181483326151516534389686065,304682366459228466641190709,20771544752475156040105426369199930,20771653708120770632952652003884862,1393964742534457083734110066581329967660877,51428270572848948342421429642343405271050875276194189782302545,11151712107529240231471714259677951496514518871,270826833519922070271475552,170161874024156650652722229490157961128,421300393317428275096749215673322404568952210388270363058885115897,2525622567353522031560629043194,11419370059209018426195267586753653369038782463]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 18043159772801662677023460832175312833399786873963921972033919703565206584212907215291444000547078279065254168683934388195245630940940292412894269556651562453346252902992797096913452814425255173038712577670696268795129052596046461282499893489587410917305951332312213994381938038543170388510817823023280602163785118962368277271514160339713175402135825660951238583225767556950811379895855754249187557940319295393735566628890220036350760969979787616680357040601303909675178745955875019151947294481176697640465533840790232107093799855686080312730906060541396647934098301951985945008851148331005926154544567289719964016109483205625564666155364318076443836121367036693728796316132686464087092565840542121330615811338803785249461191389778566651372156628023728007790613191355488471516946360311876215342718547414984963612931945756368956624135732521330872130169736065177976214778215860815365844426386796698425651421142801849447163924380300756897450695430175739974339636390199357240188545700253076072756518401255907649592988200986580716772246036783059355551171182714832837599753467844253732290731836845289495583656040013953050441495987555702795273669542119675163793608849118286503020105179427462855416272192861587077971247138779551271643186786500689311471807258065830461610010248742839226166488640776343973317447561996205250703663972836635843569397882810973558979350293513592944571801461533930745404221951454396713428153370287961361514658563021897414296004928728034537336028408437815720059543020650946343912313772290087358010710481994059400791287784100059899273205532312423451215349149681298668303584821929904153214553383242226237433681060395747016935391175786733563595648122164454402466295362355988771720518763498439545521566053382062896623906896147345908353337475160811911560468387053639472544659704558469684820270392534683607805729374245175502302888849703196036579376389240452322884020770540744867051534479431007809524832436984431190968700775764180924767134190871483124834660365602886267179189354039696556287024903472783649332685734155579284549952888565186927985607160657518070719299258982253748789844742948242632943398644850942320643400861954241917844787139351236952766946569599869236174744452674708997495237236751977388283934615016137955142097293270989707953676100226909177868210406999299644085524729390736685545433142950892396960749055980329770682917450808374231180290283441103161887820673959544596286102545892074845901900190777834877774807976469519821758435331291821211895073262873278035934660496475458548163474887062662326022014581311175740072813582462288487753496821935773576168896104956457081812105009932247000267034044638094565964638222296109554603794933450819487502239589829392969238109242331541088400172476571208399017894328111360327189030303414883945805046059644048195305051864676333311877864170215754406272157936994640397886331544941538287078318594496182599457436376642457346838593008714653197656624741735465957575230385669876541819612221907451283160932370392967538348123848439290273084256753917564754748462597254297534450202631356449177958886890389515471787329655473975065876374468000743049528159342422942199708113185762672057581880282707445495082610790214460888494085186334603973451184505759020033934997808184780270109011767809434822505683462486405784574634151660376371658159834487297588125177364164278046867875824624731418879591313)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [170161874024156650062390383752664399876,1328616569487384284585354351132468401586225,20528096412484591299289254939410486,152214131628957226345680767869098213438,18824344281914001662184721965989957,305894244352561382026788936,50222846515959170317752840143897405220975014971517664965247049,19148862833158561516762497994801227,51428270572848948342421429642343405251708062162360122987003988,6277865060162225139455740923137622704306468477429397340279,14273696622691232299551522802271885001791291513,51428270572848948342421444263851358827753929614830406332072165,6277841114919399109942328830546591289457400379199286165941,162184964378319172034105185640245969337,6277859073851518632077387717425872527689721552968943944136,51427633054703948132656352569980110721878750947270665433793002,252570520524683824658110281967652913643,295011108070923909943050732,127328895275999467740498209628342577281183353398750009980723065084208207886414308939940351]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 60786186514478731901748234106024833315904371891522864687976047339565437361558670428572468521023234775337232116469488572238493894209896558846672169184299653206118779655573264989431189910849848111185065743004146164710766006660964091655188519599869992376296802722500570249667064505597927902114107294996195103570666995240954079157705115809476868302668213946285454389362687931285774114705933443512879710691708809226244725121675171515282922940702776672483443281868876489931167132814450854107920391065181726272204881114699999737208335588017613912062689604181879927419988131715280248323837102020840271245878180001363243532929077713002388484090045227685621918892123699834978443999698926044363677397511206216282803536004446779539778288048625702610096215007966040601146355231669745476191370158213050782897369659551007413417022880691271809781841545591548848848939704049317305132616184485832432197653321356039359779648727773098005770156220544298109595145494022756684123543488107771787361323536746698218037579400335032188712589328862222167785139064784986209236259122450925874683930962255451776709851956415191182596573603467762400521858333689774796580984269363291921102015384426475523675058775530397763159594694374869372704789807566198371863085518651979556842454186112099274046593546410518151138269223490425491498199858193535115268911323793987268362666213643527424114108716214249432657764499846332814716570990418643894663390765971355017586474089188149394768536146508845727291857564238918594285388358888291540179418992486613111843867577700326739047315049057483143329385518829390659319491146303199040025414498246902261206808472349751415531518514540996996445204326394756602116353764125158769027477938992865225947222837388284060132281259097145326963787239922235136394209189611986250015355520677964559432078759923483242460575698256738343935254340641424965433659068096539413022393716647757057962833912675323312299999974956917101328338918802532262114160786295621655585503916937517971534002731167055245999698014807020223538461846305991470945399028800868551424743870874999651872606415387271219654632252799596260697507134823018425987843179188145145303079625519107701259324954724187719851374562482800429334423190810537174218549259069362858514718332857368069370206556994427817277150642055035319931120502841639683588617630594993621875359139781315552610963657859443497096278288749613080902104583258353459588375628452082897890402136080884997874957321854314817079849219720520235412219708645743215103552668464696716580584218322134784621249894771332928466819340964131732950266288668022397869674412854994094712786502681974134359301998238556336803381929103004165679967395930470523374498100403608300019273935361797058314354057257699540641683930239826356132716220053726748178417306919713500566400008690937507291796119970109909965690628960493702018349959619603734152321898381758635197190654167806044672703315197930179459430779533)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51426725805370403228803420050144886705125077868470903449076233,297422760919493896913404480,51427633054703948132656367191488064355953352889148328517583616,51428123564025234878334187972220071420938877241692258757788438,4314012754481899961489971656486581599200492347202880530478564584997663,51427633054703948132656365862260068571037479985341268237239196,28272734687019987798750310831305195806638462132237513495203266907264009136,421296777829428335637900354925288313336466185718733733987724575704,75533640903710167286225783876145421408078355620018318487503839,1303830355085057979685882976888386587757078941492517054161743304133944009097608724625408934898,41967686765321459897449691785462305996623050668947950885853503438906639348,57122207367093804464041470362468099819323901789461271637257482979037684329769494972843681198171786229972514653183]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 5597030031989651773245124487896611369055267146681765647732128984231010031320613966629517650087507293989607350595813702138869626357011501067391852602968576807938050184177576811461473710646034364508782495265280989949822228384891843601208980262629038229363391271064893569377351385379887631518305945351436528878796072734771331881058242528498352618652811967869588035353309319515012792793933604202224912577968361632456843327094222750219175975294835049066454807692923565490579500282688652478793591422390957690139306081478046043134544068018158736462208625424024101118414259943983596507218000957916425173649122624489831931895902507332703849653031765231311134786605723142262434546160659279458167519389044258202115255721784152101625879585707891827180317281072838734263317247240319287838461430429736258802959138093976860999470712899554454110013404876972457017159603862114965155928883739128615198083918443345896333262040809043414325515095708060833439224407514717223693451402189871870280789772421939585075143405809924339994481345573477068626722308349479345954376309266630762072678080179085851226780256618581597585946949236253044221588534671905614897471615167339167458694998926455631623007486825115465187671931532903534235848986195537007671014579159676464686047918232673977804888849367547677360934725961058923056590046736677737315361660092750538794529215557247397780301592666339105588830449037985762546026629334060248792330546678410295918750687633643905428195492929845958501116422376657945077491072106547999897079782376289125083009122652209010541760951797187300098785631390875413769900729542457475608057692825147721140832381699132795623939997492067127795141666188950667215961638491156164816668794574523468345011574264289604966810775353427198734363545495303051604248614745143818254607285436758059970440915197175537691558790944220725819754993331230964573494953350816568021393008383177518207363807317675093312948886792849965194740928078228501720313409345326888478303147520776255780002501362506025286824461467433896235441203944492313509519170301016968593288953441140551799246957092386766522863421983388721020403174046025330785076372385949304279884682098060042679351765337470628362325647450065235843463167336184362682082570972555493686033881676928212358924637261704507787176975631647450785451447390313906726101704161820225339091422777369050164028527298785136865450108901890241505076096384006873111670685271926339935072566022573504636432923142389708527445869429649795241366138305037217573105441125020532619519181105032164970135456694080391365297612551761119333373575501280287697284998936339264709193113951495004800308719156566874332042734353317563403764479642702322751251748662959546595950135764635936976585330276710561406094978444869648439568952054342698018432414348117222463507397914892818586546546933687875273100)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [6277787238123040543537152169908974856946739424572591588606,138854074883786007773264580621218324976745282389313,2816342263239167096406322272966561367058131203911369050861233781887538208988480840,6277676489913379300374426892847680964959618296023754753354,231605383173950818782065230020935228699984062147286507256152704303030877308304,137389450483300101886917535093269207455479677863314,421300393489091722378145653984070509632802274840763642092427429335,556772573028775635827836233024323460975665232258975205,170161873647746706789654693740540347897,170161387018469028439629628348236121594,3451292817235558296815598748224422686296492795064858514515797409023485,643605503457486573295251397876556022179959510175499775]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 20560293047496895450861039638269006086846127628646303249459596414918994910565294011277863232118596021266596913196418018405800639873666053058289238585108351726536330093305995237751175422966837825001828035619327362190363336388445388031430315311206613796163123916366789480312447372911710367100347581768292046996831788032034080582030114609855683219133409177097014160886825667054035793133833048695127538829867027076780981610973565360421816594387350262959023195213083062273023068374700684399315254290060436634303914404489572728555028347742399046586151968103125864443531483953983700470462415770367293738896819398993778867117434316766406008858549235047044083998626214311194553520515996411331319369527089762932673657959459149572247918009631549386786446675427471586548016922369612886504307629498119691897483538126413252359081914559684303192113673500687099104907672400095302586442474117870333188322356248361027060148787085049578793932527797037982280079498435242248382554401447943945759829743206774414256366291272080414966769971648983935473909180117745477312958452461122092877814720851002708679697584317723474471059762979851725873174578983441568895575243278095877978765329312574073194700473800571662852452267629167210576331889490080727464085968344361056122516656835168540820974557840982169586166852957937248050534685925615157156040065536085578736505618689385587749668554502370572215443913259454323112714085285110416024595149871330026214597611187821462120941231300393641702952561962643404405764045492898346419554802671153622967462839381440917907386815654835569197310582451133724274046365704965928587197022940771660531934181902299229613976916420941673892589095998515678659745212963056187802275505663645011414382417881172044017088493152779377469544273817792411198329909180048491710600787732368804731254965714927054962834646445994505387421920534721531860477629506764348571864182639843312829417379459273965275310410049933570373239256716679543549663713990478981925627713747604680052347499843936763367222855065874586369489240190775027147552012393700944285331613724422788544767630990068657463062710704122647136656199312060294052396375255347147876281133772828429947012507513263757944872621081123387891052481760803202480600882398599963789602126732146922832586329213332365315869649173271861260250008320875987644942665487799445615544599615139321002970204603935428919661974551088071726618548179232772732798453587303388962614088004622340168735885228725216469507512474230768238061395392408295798909825849134990024045004915418152315818599616477949917196594165088154223650381298164529658977203423956749947521997601536024001664842857498828031462205615120739361260626617839089086428525152393921499425396261415815829466471344102194868403793774302506746376230395507786192437119475146158450552079997)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [766317930897629309127737657818320430238874554453477344,28272141500726418308282737292953070076696460738739430888825362772898105319,618759533193235399728012482927224228797180005185863153241388238834,8544962709955274707741835575791774197201173940257699549430884401394562410976252186922537053865983]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3283487796147917894109188921030865157818078168389352389091675614224002386564306114807409804399103993003931453896405674569595234970342923899446512893401238372526641297241233521436994564613681659051656412565876798308758754339289778678162682756584056530847976573993793792335139580584077063106677501334903162126491779913046763962682761171397166968575280870568556668833942337741248534772843294549954854247145140009260123214462213871235740912788797680238169427094231139601551990297659252579074190232898858966610474602348323645113032400678380363369701016793190269980101410959712403061364649564179368623330942279805841121382217215689588646301658224744993794209643260160356874232335617802734343843709760724876807963462070325568162687849981931529577269983842534132421515726161724417826703093669687944260235076454394728858615700404946394837430279434088644080821763127887045464400206900498874613601361197260840329840286143106342448507754364182785049089005803701935813535565128412340685540779461985163807938492858002548371245460351880858453491127660232784217034653967508108169148898843538671498613869471085153853954614020115657416970027235718055439071784198052132562921803892503288016344633869687561945733797649712338415070051925658742047172841059278090131359278477825046076517919075105080434248986413527252054080010143543618230564875546604558082735272692196096341489284159435642803657025491533274535450379071438569451845393340980080693468064263379775588287073917633645918801623470042312816606986930552196187833987090927256026572359768228473951482381544891528252179179592334014720255838322518318123314796049428885587502330001558107502116396759038846812966737595023300949228894447099799550612369669916936288426153531240492134120232402687596216464285692779638756968912005344888970819237545083064076745797966056428842547268693754510425220385453264152195761453315633782015883294649402499805577575445052790572595452953015928188020218979017639152909441368917118982107737756981447162667592172192485662112478357238803129751016000048473274787178873761236090244773946510035392172466691010081840012790783233832625015589568835470920872920543530028172118662211324376989600370842926429509228425663201093743902924984196829248498989633522507785121255188976308782735709002647317969266085726145700798159987392293583339498116925609239438444714371033989575082428350885260899818964939000466108906852216588127289261944449633517449775458390534535742075812701424043290593440482733428631201350709565806336859669419101606678342543295902902483814514272332545990352055849717493429248122525539336512664947850051698335518764782835058776521438820214426460749992000295947270958514422023647276112380236339660793497148656618409606839608011222159980698127316102090626989725026523465842694519965887704449237202004979670468796615385)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421287737797594343250313015560394961829128727311715477007637432414,231609358633769755092873553820868188028456163707907977522027307809504483887429,3451248393634192012561805175054337801825546457206167099042053221009755,20771653682733328457074239575247196,26043812393671330495384355800762724,51428123453277025217091041862536752398072302215874676706265447,28272909865788852138953376472413597852559649602715102649626322897107437960,28272977359450083300932583676960526909125259301519051940931528090490522066,3451282950033953270279230366284659484562080693683250361112610596473339,528258391170850614411740999949553425084439805545623397309992815103]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14072952998467593807000606389995912533611770394807743017527752613548638340198875111198916474970323023228399488178979807433082390800462596370266021267216524631232095919537810916183350470756589299369046597023754633866428868850220057796244435560173921011550534756023193565007216916252681291284857780697079642190541466688671833141286831614776567193804747807814514806567468232347830165521621902741494436409185340591458522915126865958957930958150082561796821016281655677211848764359735977540727251255462491944206564223941014256313856919980997663461630733595125830425245222159473362548980561831781132577694168672188303390223924404493598686284924958636080321300105831181398721304533049093196635241352395864351299979668884232748001155654425139192025779778808718544846283555775505656837267927376601588014082261355551679710173139366964330947493897749434654144681607087094554092500831595397354772705685066477120056758215419903858429669721659252008248148973779951248024388175561360321673584797525155551030026286441360737114463276447982903493556042673914759923778101685687407354842471512616483620718771106134386678023940039312539840285414792455995025729849838785458459321597029894813219705618386614044587630631413839836998253359516495079754723392640336891154685407189820958828352827542135219927080716618339101430321997213528677505336846429393101276800866857850815383790571061769592993023791999232022579491201319910512969295615172514899704657335139272556953549317724232910319079184865691631597372286385473544993681375293262275556601462272862353023882906563494337653254912071180911146035756120391539670335443752644561340290461196786898035717738582701455617013847813943253345027972141879337156047970069062999409728206097555159071043797062538349437034472860174878332174993583586878701069142252790501711194170808511232764301721886868879492886818927424131075665933151417166653078069828260636509449943745090355620146179141796570324540875838318644056743827352969201527140809726884710043179257018380067502350870417501733390005962390473281295944797330255230464325529234070727829353675520406543556205588539307485067137625854998905089105843951426755547879435872858610469552954656984316967110092613202966789528805229370211154348759588526287758770567351703584458085115012605934512979680569811997784073672474481376384587394133000032665280383533528995548075950960081987379431345975657518291062429331472539154184630119561805713724530522969686124897503301610917695620095492161323610747615539066891594672617215045583306951014726573088844007063855916513690767462221071726887543426711571454854104528262447948230083368959095982477968494447673988215843917783573326181688491742963060712519346934623114715808262069957643250536337516536595411697366971791951092338528838006669942934288044491578569234640844312951338196026262141)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [421287737797594343250313080896605281507881693831971254734601079317,766338757474378127114341039164998302655352647424166763,51428246163668504149442856639982243388853020165211149201853304,421300192572772385992235881603374764074519389210670559945630174176,1897344770553539000253596531749942768845144243239566652855971119396872881733127167]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 902001476207560353397657216628779188261923708340358631823188001258982141113561286539813688262682887267334383586899701633361915667833501773071601690021533612953024710857199837702091853717973829765124895474253886897263715260945257695305386180172858685566351859364445533227268400555535472026839411952498760318003237579088691027849913502908610424235063382136558223990118240304702203349345692534150989271014858948982110453973121152698669472993298163871742922902555779478583252218274907550573343063010301200695890812584461194300722683189517436278800393902004032368957691338273832871552013180097048104775066396472659702450910331208040078769788834867934467458582837114105849825172073459525645781076785063248620196615731655210255560139934875533656662413458011541747829918400684671048640721261213899747700353106062146361069207715910053293528168328005287857591571164104208097036285630584569091200930090685537522870230239689671515537760961694585266866681892427904883903782685254378800011142743826916716632456563847393484432369808190464992929956099783429185482728115882785901245195571983815899605668403564959122803300246946239964323634585815501003839440106424443194082918152463264102557833827844454384620109414049458490267661867815207532293612159050072867173223580730311077333307612101407325758394757136659852471982394622197822702486858378810229498983378116901289157859613374586971449290443303089941401034314671935491124504736335710573648942109826862648560206650352889492425494268025046189898535262641070935089727628271494559456878495615372349729650869335235118942375467990630127531077126840382047106679567306457393682324188140762648385621914146952385197818758105058269151260042365556441949433106191355007556036682906242760580201473438733286716715346013069761643301761856513025924401242585611200763580942682977335476197427586956508236860384348880835982379848900594464927439848911393704259576532786283121967780478008215815834634126436360505783969723253290960125937998760253791806255384205142637250247203768991380752771987016356611736457629127984634488817221207165950785941423979354880327077349760565539313249532994755247855213909456078136346622237626614623513919073228822094094534927578071283454324650759080319085193380157111446662845619031203917840802745522037719310094622757802867087608900376382606402428186778358607879607079309345506120630385164358199324420831518338259017349931709688634239974750886727954984121992882698897028013602620310515632156789877222924073557971352186944135370906337866703254889569633473357742135083158637998121638136104835592876579641144742227596525537238485527600732089465984928713776223441763116816280652973070357541913057818658712155605226748693890980403581626864601065997845176955657830271876959545893452150114442315695404597080118292287571479741474549797031037)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [766340584351424790742988793771039198009127217339845785,766317930897629309129684798900397892052899884318870946,766317930897629309127737657761499883663263670209367519,6532457502720782869647601144377910464603694110590620991067382734822170463515570725507404920890491590935596533,1043088257597758684457923009846311275383184866624934865760154513353549893508543651616658476543]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 591988334678426507027982021586173731460752489994301048228355963322895000356094421763871857469290804028473200866210065598921599783569015662478107117714124837579450480665515434192131141845733380554489528699490347489782752271491094495733244558243669621759558139407061945487255379187899192362206379430346981083684172604398614982240486996269351910392903655798503449896779453208942157244484238571799429381852563248568497875793949835334295228341296386151237629671260029692621663516624818838588305827037113921512874297691432734089364924638280043326616243009070574156031006688161693404877786289109216252668903609582431715749748623150308096530294109906899140979266826101114793804899962461928627802537696546524841860296870428179663094481297081158688902051021537798594738518083502532802742576046394035053821125548001014352159315860699818054261079864393871506277861836196732427971122591904583179385093176007604823541328504680283005880648446172489215243352241520088596218382328458454731382519993698777577465282655311425200800748830844079169098662968806396752148656048754985383281887302395172515599160222432749840958069008659469350177115804877532991814345817297975778803714366462666919919275817576236369024673417909456113486049259610816903729443844941679265718785864021626945545269459442679937587239859419306744382621688375167464235147962969525011410921271513549237969588208198853987022336152418846763759799771391673296951087088988049802214352805961789135836940928560671832099668498228042540470999334539666644933508248149183353646471686145488087746243174471816711029947270282945469979089565127251006286187596977036493836078306395569272739381329656085795409264138692109595446275272476857391371615180440085804627615912794462918954112494529168522177629440566762422137273692673700241310366354809135192910512284758528138900675814996948687470379177708128155661111083700692157222705316003138280873535123352166401447776552818848360292511683507543454630373943222959855684571069990298560722047488384309740563656031120966434794359506105901472602232295290738179633290104857880629805626193859088276919988778609197975472680908457838379700183983372206425119913686967543250960248745823092277578389610713413027587310503226215781585525798439743328834957733434568140793098475846244021301971807957575384223227379941557292303634146890690327347666248233686083343717981837707704921499959317774176108070987986016872638622958862053494111085458226681231172042119648934192332113845205318587010498176964529502937608048477513460179642295000139788186643186111454843064562559844328097959159790382935102575525932888980561840620214211847108722274175954371332230102882704879546239585683660090914301162207031308048262146093450726158805584149251668009837043782103124556825488953983226578744947678699194963987344)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [93544669299027015274382038300964341267484214316647]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 104 s31 19968 (Replay.Compact.unpack 104 19968 10833609047895788924071631704435132996376628704469991103294063185346322649220518730397604707134165765929866633153971730690537415371709797956364508089664933217571391170116290157015091255123277873458656348237451318341614945610873108088166318606971199353947934243045272842588157832038178606350475342501846980617818896437436120105511708575460838803610016572051508196245393947413089357277867626830236390625805026660533998519859624982647865113717881455914196383453820343901343700828895878115280196723610904436354205938616925705646581228535590423436)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430350745281581361996522141025189728457624503310391105814528 := by
  have h := step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))) 20071
  rw [show get s32 20071 = 115792089237316195430350745281581361996522141025189728457624503310391105814528 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have bit8 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 12 = false := by
    have eq : assign z 12 = true ↔ Seen z 11 0 := cell (x:=11) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430350745281581361996522141025189728457624503310391105814528 : Nat).testBit i → i=24 ∨ i=29 ∨ i=56 ∨ i=58 ∨ i=65 ∨ i=153 ∨ i=156 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430350745281581361996522141025189728457624503310391105814528 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430350745281581361996522141025189728457624503310391105814528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430350745281581361996522141025189728457624503310391105814528 : Nat).testBit i.val → i.val=24 ∨ i.val=29 ∨ i.val=56 ∨ i.val=58 ∨ i.val=65 ∨ i.val=153 ∨ i.val=156 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
