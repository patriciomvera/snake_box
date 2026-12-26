import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (.fork (leaf 20341569134595) (leaf 20341837570051))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 39033266823171) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432581) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 112709673787525) (leaf 7527046286980976582794))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)))) (.fork (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 88520417992841) (.fork (leaf 88520417976457) (leaf 97317584773261))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)))) (.fork (.fork (.fork (leaf 7674638256168252833928) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 83023128322179))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (leaf 116008879808643))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 117108257235091)))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 6641530511650192507012)) (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892))) (.fork (.fork (leaf 7822230220957885309060) (leaf 1237015)) (.fork (leaf 47830433718291) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 87421443301523) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118208171532435)))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 13745439023113) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101715094462613) (.fork (leaf 101715631349911) (leaf 119307817394327))) (.fork (.fork (leaf 101715094462601) (leaf 119309428007063)) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 32437673631771) (leaf 50029859676187))))) (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 8043492070650799079562)))) (.fork (.fork (.fork (leaf 51129237020685) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 52228882915343))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 122606352326811) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592727) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054))) (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749213) (leaf 35736342749209))) (.fork (.fork (leaf 35736342749201) (leaf 53328528793617)) (.fork (leaf 53330676293663) (leaf 35736342732825)))) (.fork (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 53328528777233) (leaf 53330676293661))) (.fork (.fork (leaf 53328528744465) (leaf 53330676293657)) (.fork (leaf 53330676293649) (leaf 88521357598865))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 7084274890716363292816) (leaf 8265006124671624773784)) (.fork (leaf 8265006124671624773776) (leaf 8265006124671490523280)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 54428308889603) (leaf 91820295217283)) (.fork (leaf 94019318472835) (leaf 94019452690563))))) (.fork (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860)))) (.fork (.fork (.fork (leaf 125905424130211) (leaf 125905692598437)) (.fork (leaf 125905424130181) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526040113556504708)) (.fork (leaf 8412526040113757855876) (leaf 1368103))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 96218610196643) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005338443943) (leaf 127005875314855)) (.fork (leaf 100617059360931) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 101716705222823))) (.fork (.fork (leaf 128105521160359) (leaf 128104984289445)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))))) (.fork (.fork (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))) (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 58827026571307)))) (.fork (.fork (.fork (leaf 32438613270563) (leaf 58826892337187)) (.fork (leaf 58827831877675) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102815948431523) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 103915460059277) (leaf 130304812884139))) (.fork (.fork (leaf 103915460010125) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221931) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622097) (leaf 62126769446959))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62125695688721) (.fork (leaf 35737416605713) (leaf 62126769446957))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320592)) (.fork (leaf 63225878437923) (leaf 63225878437907))))) (.fork (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 101717107859607) (leaf 135802102669463)))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66524816023577) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 136901614182553)) (.fork (leaf 9150449853405299277976) (leaf 1531963)))) (.fork (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))) (.fork (.fork (leaf 94905178124558541550600218) (leaf 105016045559979)) (.fork (leaf 105016045559963) (leaf 103916399648923))))) (.fork (.fork (.fork (leaf 103916399583387) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 33539064438813) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 139100906021037)) (.fork (leaf 9298023808193998979228) (leaf 1564735))) (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 140200551768223) (leaf 96718788228421268288241712)) (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 55531042054213))) (.fork (.fork (leaf 55531042086981) (leaf 97926090784102505085681668)) (.fork (leaf 125907840344261) (leaf 125908377215173)))) (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70) (.fork (leaf 198) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 15503909063)))) (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 48933703852103)) (.fork (leaf 57729796874311) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57730333745223) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 119311039013063) (leaf 114912455614601)))) (.fork (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 1679437)))) (.fork (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 114912724082885))))) (.fork (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (leaf 62128917192777))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000))) (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (leaf 132505178579089) (.fork (leaf 132506252353737) (leaf 123709085524113))) (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605092909203)) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 9003002018649834406084))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232641372183)))) (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (leaf 135804116066455))))) (.fork (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (leaf 8265118743802991411352))))) (.fork (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187708924056) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733373595) (leaf 122610245066955)) (.fork (leaf 122610245001371) (leaf 120410684874907))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 53332555816989) (leaf 51133398294557))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 51132995575837)) (.fork (leaf 68725718556701) (leaf 123709890978005)))) (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660))))) (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 53332690034775) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 123710025195735) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662)))) (.fork (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 123710025212065) (leaf 9445746397716005191888))))) (.fork (.fork (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746396616225063072))) (.fork (.fork (leaf 63229100073059) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130307497681093) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616135)) (.fork (leaf 57731273252903) (leaf 108203214782563847118798886))) (.fork (.fork (leaf 131407277777095) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383))))) (.fork (.fork (.fork (leaf 131407143297191) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 62129454243941) (leaf 66527500755045)) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 66527500738633)) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 136905372803303))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (.fork (leaf 132506789159081) (leaf 136904835670185)) (.fork (leaf 61030211084363) (leaf 67627280851019))))) (.fork (.fork (.fork (leaf 59930564976683) (.fork (leaf 67627415068747) (leaf 61030076604459))) (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900137643) (leaf 131407411962059)))) (.fork (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 132507057627309) (.fork (leaf 139104127590605) (leaf 9298240007368015970476))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 110620845065368920025317422) (leaf 132507192090855))) (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735727) (.fork (leaf 140203773485287) (leaf 140203773485231))) (.fork (.fork (leaf 140203773452463) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762097385646)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 62129722695761))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288))) (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))))) (.fork (.fork (.fork (leaf 16846315731) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 139104664576229) (leaf 139104664576213))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))) (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (.fork (leaf 69827377979507) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 140204713140467) (leaf 139105067229419)))) (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)) (.fork (leaf 139104664527037) (leaf 139104664395965)))) (.fork (.fork (.fork (leaf 9445872513900345131228) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023841401)) (.fork (leaf 70927023841393) (leaf 70927023841345)))) (.fork (.fork (leaf 70927023808625) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (leaf 70926889590897))))) (.fork (.fork (.fork (leaf 70926889590881) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089889) (leaf 70926621089857)))) (.fork (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3547567) (leaf 3178761)) (.fork (leaf 3211529) (leaf 3227913)))) (.fork (.fork (.fork (leaf 3326217) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3424537) (leaf 3522841)) (.fork (leaf 3326235) (leaf 3391773))))) (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3178789) (leaf 3195173))) (.fork (.fork (leaf 3195179) (leaf 3391789)) (.fork (leaf 3359023) (leaf 3359035)))) (.fork (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3547567))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195205) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3342673) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (.fork (leaf 3424599) (leaf 3359067))) (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845)))) (.fork (.fork (.fork (leaf 3539301) (leaf 3359079)) (.fork (leaf 3178857) (leaf 3309929))) (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3539307) (leaf 3244399))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (.fork (leaf 3449251) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3539325) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3539327) (leaf 67)) (.fork (leaf 195) (leaf 1138823)))) (.fork (.fork (.fork (leaf 10201653272) (leaf 10604306462)) (.fork (leaf 11275395112) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 17046757502) (leaf 10201686040))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 15033524320) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 123154966773776))) (.fork (.fork (leaf 131951059927056) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 92369177608216))))) (.fork (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 123155503644696))) (.fork (.fork (leaf 131951596797976) (leaf 136349643374616)) (.fork (leaf 139648178307096) (leaf 95668115193886)))) (.fork (.fork (.fork (leaf 98966650126366) (leaf 123155906297886)) (.fork (leaf 131951999451166) (leaf 139648580960286))) (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 13892911144) (leaf 123156577386536))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 136350717116456))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 98967723868206) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (leaf 131953475846196))))) (.fork (.fork (.fork (leaf 136351522422836) (.fork (leaf 138550545711156) (leaf 139650057355316))) (.fork (.fork (leaf 17046683727) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 131956428636256)))) (.fork (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)),⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.upC 7 1 [5, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [9, 5, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))⟩⟩⟩,⟨⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [17, 23, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩,⟨(m.upC 24 0 [28, 16, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 24, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.pinC 34 0 (by decide)),⟨(m.pinC 34 1 (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 42] (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 55] (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 60, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 60, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 62] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.upC 61 1 [57, 53, 29] (by decide)),(m.upC 61 1 [57, 45, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 3 5 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 17 0 (by decide)),(m.bitC 17 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 1 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 42 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 49 5 (by decide)),(m.bitC 50 0 (by decide))⟩,⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 5 (by decide)),⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩,⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,81367350284300,310099059052557,362875617185806,433244361363471,327692318838800,362876690927633,433245435105298,362878838411283,433247582588948,433251877556245,50583172648983,59379265671192,332092513292313,340889143185434,464034445496347,393666775060508,464035519238173,85771840229406,94567933251615,217713235562528,367281180872737,376077273894946,376077810765859,499223113076772,499224186818597,57720213543,62015180840,53959954473,62015639594,57718050859,62013018156,195734815412270,230919187501103,178140479787056,230921334984753,459649822396466,477242008440883,512426380529716,442056560644149,477244156055606,459649820430391,512430675628088,477242006474809,512426378563642,398961164933269543421546556,58794086461,63089053758,55033827391,63089512512,63086891073,34536232497912903700547,178141555494980,204530908565573,239715280654406,178141553659975,204529834561608,239718501879881,204529832726602,459650896138315,486039175204940,521223547293773,450852653797454,521227842523215,486039173369936,521223545458769,21745864787,25503961173,29798928471,21206896729,32174977212080062009434,208930563919963,490440443531356,477245765029981,490439906529374,472846644777055,543218612277344,490439904563297,543216462696546,208932176760931,208931637792868,490441517404261,486042931925094,490440980271207,490440978436200,481642737930345,34536448719079703908458,244119770468459,230925091967084,525629111111789,512434432610414,525628574109807,543222907768944,525628572143729,244120844341362,270509123407987,239722258862196,270509660278901,244120305373302,525630184984695,521231599505528,525629647851641,552019000922234,525629646016635,31947657340,33021399165,31410196606,31409672319,31408623744,33021464705,31947067522,31946543235,31945494660,33020809349,33020285062,26577834120,66311590025,67385331850,65774129291,65773605004,65772556429,67385397390,66311000207,66310475920,66309427345,67384742034,67384217747,60941766804,60940718229,302267762492004626020765846,274910391472279,266113224183960,266113223659673,274909317206170,274909316681883,257312835670172,556419732115613,547622564827294,547622564303007,556418657849504,556418657325217,538822176313506,279308438048931,266113761120420,266113760596133,279307900653734,279307900129447,560817778692264,547623100190891,560817241297068,560817240772781,560817239724206,543220758712495,543216463745200,279309511921841,279308974526642,279308974002355,279308972953780,560818852565173,556420268658870,556420268134583,556420267086008,560818315169977,560818314645690,560818313597115,552017925607612,552013630640317,379611858025047785011482815,25962752060549764190503218990452929,3723878398533908715133967536323,295012731564574974149791941,23909610725211147210952,2416152778,4026765516,10469216461,36780085455,38390698193,40538181843,44833149141,3490025687,4026896601,7248122075,11543089373,37853958367,38390829281,41612054755,45907022053,129756063437030,129756062912743,411266478346472,402469311058153,402469310533866,411265404080363,411265403556076,391704363136410020340699373,31289353326164871090414,33650536567599693697263,394124871286943072905269488,33945864629959086248177,191337842970866,200133935993075,186939257491700,481643276636405,468448598135030,481643813507319,472846644646136,481642737668345,235322603573498,508035851194619,516831944216828,503637265715453,516832481087742,516831405248767,110874169600,86178107649,2476177510334501902959153615106,305892768649057683332468996,2079965361398734984301899256070,3179184782133857213496648732937,110876397835,29856974723800339790458176694391052,461828554846805744978694414,473913975381508598435877135,2535607095586705494856107430160,2297839181240535331792960917777,23041778044314926414897535674814739,3723878398829110705291095970068,22068380863841420033864592079065365,295012731600610359648588055,2060145022143449308805405741336,2476152119350389026210031046938,116243075355,301056917940763964056211741,2416744296976998214624686018847,2060145021258005580073207730464,291385511383846930658562338,20771653705709708026163038458679589,228513546299462681098326311,461828554846805749273661737,295010370147117758516138283,278084965896596592349352237,3268312835528038054057002471727,291386101679666085457367345,2416750342639168027681126224178,113023684915,297423793991242605182685493,308311653576219430940381495,28042366043830084112697,229723062631056051436032314,102284431677,15416443854579744614076152982016318,110337495359,478750269027835068952154432,3819501137640591682,301050571450086497807700292,308304126367774272855937349,2525627403204806843238224007494,2198811231504886504404969623879,113022505288,2535609513438380717716632736073,37783417958417406103883,3783299521305122794240196153676,170161387127468202615645079795671437650,470287788290532664729211220,20771653705709708188292620749050200,470277161668759962972721497,67797605706495997883648211980384342365,309522645683378482124132703,2416744297419774144189433155936,309522645683402684265075041,1881890119114936044387171766626,27009186215327559356771,105505788260,3723877189608053071708579172710,309521760077484981921517927,461828407236833154376339816,3763492480381354750471275680105,309522645521242297663721838,111948763503,301056475002715806500065650,309522645683343297752043891,309522645611327497235796341,309522645665370692764242294,37783526058004213338489,111950074234,2535592586410618522293267632507,309522645737421677652578684,284130628156466261864092029,37634727005355653271935,295012731672674566863458688,3723878399419406515654096589185,2357267556681259363553881133442,1881880445346907620353327534467,101211345285,2218609806404935159401411449224,2377066125382031045289468236172,302259054529800367040696719,2535609513438380752900200042897,34536232493505190302099,297430878405763610013012372,2357267557714277038278685790615,309522645665335495506235803,2535609513438380695724521132445,2436495720376259463441191571870,36749283289814641971618,308303240906033336071000483,2535609513438380711117683921316,309522645683349892941975973,309521760131528172617109927,37192671561568915329449,302266581756288516842918314,37192960000856571285933,309522645611314291016176046,37193104116044647141811,33650104160455031427509,25475914766626949163754738743677367,5397422868257550026249611619783533401472405949,1782828317094343950865952018881,29856974740725743986936144111047107,30830530399284500837764638853992900,301058836456188620449812934,3773395991840173693417729036743,70456386216624323759461067773664432587,23041728506159402222755218484400588,111946928589,86177124814,2535602259293131199580342620623,115170382288,94768239057,297423351269384840449135060,461828554846790351815905750,3367340786149004507199608328663,30992789678531565930422283925426648,30992789678531565876414272769593817,30992789678531565930457468298039770,301058541254246842370396637,297423793991242607867564513,101210690018,479958604479581744309408228,400169500385016218778800613,70457359891139638563532955323616924136,110873776617,3733781910583005487027845075434,2832560357779561272978568679918,308312981777792938081489391,301058836672297609680687600,24502240263406274219370601326875121,3783299521304960605267365433843,114097164788,2047375332365407694500056957029573159162357,696981374102783355927101626065835537732086,691534197451419366315262964140858274222585,3723877189608053071699988222458,27585315141253940271372237661835772,276870283918123871910334973,30830530399284500837703066202313214,30506011840789780536651033703387647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6456508143232087104662773962760591034991971623796762347723995996539918971463673583565792517833307317595971369593746382854453175625047588962856286459129926728563240952720114819095106518010797113306934016160508899275081761619361382938945886504285365899453049016681020581707698425056374148611694773308099549091821474457033822424163662344592402038610099382422344820740086323215970712573706532584407319385067657948434874409747353599121129996191313890495707975447712591223787306675073439220073519696929482091084267730330455398427687613472283953834503954776312738537630822721756653250337908867119715584189852241463329902498363990038095478868007782023690645434304713566250603008515312676624524003740221796475203665108136144264662103371137887215801399256834350746113201687361185537993230750978329207158786743057395829204098404366586215798618074228620523055494506926413780533220988060743926446070658611889165233727090476026469113895268700829870824157349124090726455354511423790211454504724704107490748800334726692642480033672185682231811654406985328487046987620991283943163062881654119073699351338238243391855837717361513681278573478172254406279427501993106889136465689182390623374236575248896089663541443493613023912814948044995972462355628941893453949505513987688055108324457651921215353678445520175648567740299022940970192097431850739355875372155015765001139314809076330161389597046169877202308216294162152682720079559108578971359445060814762485979280993254629110986512438331034209930386659672271656992242540811465248305090090143423032923938236834524332964988359433103753463737922090950699970250425680844677037123928857232911545358697005625259110091392185570378916010275430253130010347342707465993692395591572149954845499664253943664560026188079903529315123516579405265447502013056312016259181876629995445916374758139041256733777246057369824329947694368019111871354655632825371450854583855932843932419396526772455297070712830870409812832410033633443939584788921230549876176129654424779808264374118521402161626344494344566395584000994957869476872062990265534038093130841344208568247391551870559577708122948919134781561584179763042436101797221699580637864977287456718723249620675322069059562659117192739822058688548889155516700303361400251295052427893597585897819235723745450356111643104751387541516870033116055855958737624859341616273414019008198015533419870039803044209458677373540516400903496429029902862673401921305420493671091334331983656628476963068844096798066284919163152404685926751399598336711812729492529974066268002893430515243703475851591066788489567161085462511684998633467136163061278404192510093015635681019776911392215519763085830962343869888184938257894556961093635981886648157184427878269152272874105978827814260617872456379424162286963242465142378673165624807450770796801872634316860274804609253886215495594320919643885298561305383033139980860339037300687662648840566901260387205753106803690331004058574614269353352744271615859164270344331384707586338940871805182400546869435715340363094462226310982763371122143648589967174055478553485079218276121768208644722329840538835438917621941186497884959001261313385658767184658870014990772353987045773320082978867736114167958180088028317532929993364260845299820341003877289642683623162586262902732208200011960011554172404918597412120116477572816392661566134338347741666989714578891220182155878488515417303940898989813784941093797375852010835627102126580692337915266663266873166212383183692019375696440100316020698965248574237719438155032070733710557457042249355545848649920529210036903667485624396478457832687380440216686947565259096922385151135061029113607555751823358483472875276385466396166207215114008578724126382462572196392339817680480150482879924240070168227641720152809580569610189431801454610122315355903133278390128173841719431721312529735059476294630236230352966032220865272927806995156458230282333873024686633883839912593821828409995233557541102327666357632899087792216664655933344714807836050518022209368405583261243060112532906544182013799441562686807717149889801754271118660477979535423670216030089117529708723391329687421943874783279137741978998112933925846130297203736568120687053393178657398494783037986214509642307861705413620273974495215787269205523898200348870792963844676595723313072794197405420013604757773356138342791518224313338967560804107752919008258)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533908688737902825984,28558900509164714133691705498046981,2436495720376259463445486866950,3367345621852282965716307153415,25962752021863695313052498836361736,301050571432061101766021641,102821302794,696982703330828645146361929322973008728590,25962752089563983969367094224261649,25962752021863695313034906650448402,30506011840789780536712618435154451,25962752096817538850997489246409237,111947452950,257527470516024240295744023,3179141250915274771736566305304,2476177510334501825987165655577,114094019098,113020539419,110873252380,28558900526089675536221329599468061,2268127411667032521142139195935,1822468994867658184605565194788,3733781910583041515824864039461,116241764902,29856974740725743914863152077509159,36749283289818937463338,105504739885,163514598081719703039442596497687450160,2505873560773080484673673105971,34831632655246777520693,270824178341835507758273078,111949287991,285340734711801393967174219,696981374102783355927101626065837685215821,489630011036498777707057748,3723878399124258614864468775511,32470161148251430589017,696973397761173752458366480077895551160924,84415795448678549124518348053125010014,454574999821002989960434272,3783299521304906568672933286500,85080896283817780883480220993607144037,3723878398533872701733869458023,295011108088938300936131187,29856974733472189105270564448539252,85080409535713575534610490663407587958,20284846164662158320711406885868153,32321614270791040504443,302259497323733320948093564,297431911243254763545629309,25962752079892577412450068075025022,2436488466673677744489534001791,32026394321216353145474,470287197922664710911758980,459410703171527897864082054,295012731564574974148907656,25962752021863695313052498836492937,680637185043761743939122031412482794525322,2515764992124333300175624344205,2515784337298990773604500247182,2515784337298918606057688928911,2377133843235266637691430245008,278084522940494462989243025,2218658173032152656622277759634,2387030109256473998780303807123,2466258271770738336373847757460,2515764992124405432542358540949,170161387157173928150219480681946944150,2278072040624450910164612682391,1393962083348219515827364025311779136082584,170161387157173929478096823612882948761,2387030107042252196196579414684,2466254643222374047011697201822,3763492480381408751883483222688,30108185147923100734114,32173968282603196322467,33945143970446965805732,34535439789602838221477,31583672463447323906726,30108185147923906335400,36750039967126250623657,406215605132538870822867626,340930363831959589640278699,360275538129070279925764780,442483380261475680100225709,319167042423477278177628846,319167042423459685991584431,253902021312832249476518578,406215605402765844656951987,406213243949297436000260788,151133585431458815287268021,279289906697023172663087799,3783298311641415378067088446136,35049271596843900279592537636475577,493256788495342665231176378,493257378863210619048628923,4278468280955347790035913347772,4090301392622498481251604566718,4090296559280619463344416559808,4209143638755366494641562391234,4129915476241102157048018440900,4169524719433412293938318611142,105504936647,475123491568991181428036297,106577564362,109799379659,109798789836,109798986445,282920816586820938068792014,282920816586820935921308367,282920816586820932163211984,282920816586820940216275665,282920816586820934310695634,282920816586820934847566547,282920816586820942363759316,282920816586820932700082901,34536232493508411921110,2317687329479237118062435766999,30255578934535570723544,34682797512225863111385,4863988760683451100,26566446318966466548447,26566446288180140970725,309522645737428285192540903,37783417951811477476073,20284796639806441709950702827737837,1198451700629332496592531133169,19797969280834683930489893802906356,276876482852898319552910069,35420883269812655395575,897986070980790432665326748704344868022670013302510332,291385954105665107338072830,295012731618624756815860479,249922448552422044946299815446302200576,30506962616218127946426125511299843,2476148492572930182314990342916,3819512132756706054,2416739461273719756116578145031,2317670402009005334650303419144,308312981777792936201655049,302267467019816075650634510,2129510768264001333967905723154,2436525944407211570107343934227,34978161647371867460372,2416739461273719729718365950741,2466254644403037725323146433303,411048357058066173695496986,2198811229143595156785464644380,160190797717480926928280161294508757792,2228558066273847025726294823713,304675870953345364148523810,2387020430027524740010880537382,279289906678997778231399208,2218658173474874514391306998569,27599572119661793907503,27009276309303088255794,163513705180270131314024230653755331379,17769470778161000238398614088028981,3921925832277013384419533460279,32173968282603196486456,34535493832798366831417,37783526057994817868604,2268127411667122595333709861693,2307797108824709400086336639807,2436553755900015493231129432896,2297837972314715717163786212162,158193547912549007825072134718018425669,2436495720228595432264582239046,2297896001934901052658784932680,295012731672674566862410569,2436538037945628872629344211786,2228535091959916952035344520011,295010370201160965587342156,265995560126495510560412495,1388516896887678726222996641882120607732563,15173025213057470253266557074019159,1350403944430539332438731522341208832807770,298634195532362128828273500,2436495720228595419067758449501,1339506269842891821955671142605384213730148,20041100651352135686653646905906021,2357267556533577324573147829094,20447154954256206821151155791467369,2535592586705766480249178592106,295010370201167567220511595,34978918342278345528173,1361289658887129437629985902476271889814387,2535592586705766480255890494324,31879811277092125315958,1285060426603059688532028858361087620944759,33208084954392925541241,3763492480381156550297638572922,2812787161613437932002821411707,10259567930148826142444139167472692417766495102,2416720116099134423836301366143,285340734711810198651147136,259947093583189105867264898,2436561009897618968197820126084,461828554846816746537980806,30992789678531565876414268742538119,2693894148418124077380078539658,309522350427382521721099147,163512731624609156033699744005774742412,1361292982525234388692270779564035243086735,229723062631075845329589136,36602375944750834127762,26566230119793120908179,2297877871589705892966401479572,273244834714925284021343125,23041728512206245164304391738004374,2218658173032098613426749313943,85080734004727866412416634278225384345,3423140386208715675,2278081712621303637556715983772,2466267943767591063765951058846,31288920883831541240736,162184639830034395465161396604795720611,11419370059878419459031375159547254687290495910,658865096222845462188230499495441822290855,32617663014660034663336,2535592586410672580881959850921,35273309543754053522346,3763492480676610709049088316331,303470489178688600149726125,3723877189608053051911195857839,20203587747838631042323408844624816,30506011840789780536712614946050993,85080895838114635599865756829499790259,33059303711606328693685,11017880379184799089522345387263593707629843384,3763491271455481086042254513083,37634781048553328579516,170161873994446090742926733858180764608,2515764992124333300174819038145,25962752060549764298615998326019011,1782829525430318214067821089733,2387032521352242679496432882631,2416735833167915194939288622025,20528215254729396253992505972134858,309522645521213711166444491,2535609513438380717724418380748,308303093242002159461766093,297423351251352848142472142,28272869506508217428979976880314505330977355063897024434680854067422041045,2535607094700991517154474824662,763340122917422698547966471009646842069003701438780383,93547479525076172403208081895442075545987331003363,309521760131583148199023590,2535609513438380717715827430375,20771713134087214659384079620969451,6277865081356719887488644578756705666195658688934958470131,37635789863667294770171,20771703234194121025409086829892605,91354825628437007683195510259393690499574068777983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1962152555671763466898771084105680423771404857731745035646320647222294943356225879433211636322716962367189123248931170927114023258953349787857250664342841729233468954048409682218984409653667583022955712531171075120551094556759093214024032195638002471019793181538032491421239800940020801587178626048252354848281262491826164969171018249194123892603499954897111816935270825175492154120342776781486299584250898775831964051343052699424742179507595510251159700328424220935351960530412344025329799254278733787890794885430598875905196291653082729427211676077419793691574450720647777166880202147411365094664478341703301108462329359557898061650511740454550641718222495007385107551056993001895399508010386307273680933461009829536079039968935214103532888130226820240341148050449583576630533376634684969896941283742016648099284189598528134594854340162411181264818242910253435437814695509610021673259510354274374601958250919812145626918668889174297226319943189979394249172419540520764865909327622789053719731837821165049662410850975050917515794238552082926470534390524395086981637893234027051386578270237982524309306891784537038377002580731290700374457388049752453233229468499176100414661157658495839717584247114670494790837056527128969693777140331325111558953009012012281792093144108455284641734765998553112207092743031574867440151608108732087685605389266530467994648138595758196462300159021132824179844465618258728016641668360182646952662320853122558969241928786484749519706551328438683699259827908483789355558903146378977343734788623297155608314992788038255768860419282344162718146260404079691655515572673708452735060992254713044887284885570928096356866156874163708401243483186424177403323092279697482502291338340141924557655898749801775592790672610758195508833653805749928855581934140179896026641365852480593947206779100183160704405193217277411112930994497711934270822340484535096387632888875219107485204208574256212038272505841188195169309150546385305143948631691413315244409055047081067448735772776655964751243215131000049691023676649022033650340888534170706211772057345327046924307578240229679283862031044429187872380903034059416426670630186507271471345418716357298609716502210293425884527376849853030616239361344885551391004641619721068983732297718540140735293334068135032107830270217306551269649297937156658482780489152212358404603516440657979186832325873540583867167321567139574644751950667585948290759998582627874737060773309917548779185810872928098740908992681719193480014819174688968267786303090834260931697893602842558945529765027308931811003131603659860334659068699010911229177677823988143646634031257757987331388511160200645750363149732720611575253054462080627844028554202811131224947777694962990431937905531087759954412159904480635840229945930167434596001942194359553613790637515871059015582097786304331240896014524894273030528117158453117837719060313427385010806860559410265739004925891229611738293055730617688576727760502568104421218448974175405159273520510414851342791977396720502954837264008072526442729932640457115895823654207859524432227669143455461898135211150237724383627377164234299365356948895080586216038093430842483246178884813782672424629752257149363842349791342056999843562211245553870876005744961159235198403186725386006198104416504137053718571703635678200595105834221652099100433116715446350530444427955819490226203209519163783460524321957479676442008241149542063957246269698348135727171209091940791205373288802921985309321146402739015154792807565772616267657453977552556205646495755675222426097614820173648398399698883503205201070505529440558698014895775351704128815523866734259955362086602065597445269861244509475297854259669949631247402405213815480497762314334176246737274392517149240636140289720633862316900606166605263725528689300241584994526627514106039185824456101971212926514723931699855119826411765416959450844700375695977716485558499802283969574545361166596292542648201548543110896348140220506491340969360793289316)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309521760131563356989199397,36306507388855183971367,2476167837747515523384649159720,23041778062448813709110373809427497,3819512132757787690,297423794045288006176937003,20771693325836921827445923042825261,2476149696628070683185024570415,305892768721132862574302258,302264220284781517201019955,238184952586128548187149364,2228552017806835285576793920566,25962742176372263129407868882031672,2099763938661282206735015777338,170161387157165460799181430658956923967,2476144861367676229619079418947,272040631477986096472167495,212694653870081251430629978591428777034,37488107906035924112461,29856974740725743968868964479964239,2436525943521749829172438275152,302267762492004611255800913,615300976753017211059428764651775691265107,2228552016921805903403476587605,256318840042486368486102102,170161387176995477069626962895728022618,1252388663023489107927883102951678899000416,17688044003908358672250771307369570,74445774203715786664649797383481398372,3723878398533872664338930373734,37783490022612004639849,3367337155682124784364033807467,2505882025615091100518956274797,2436545286334863663240038782062,34978125583382422361199,24501794604991983818438259325310065,2069166696128345225447508863867476994954354,2525695103493445145635467236467,3169263123504034417097611056245,223678285904736399758464119,2060175245436675758910058468474,243021246520722781740602492,4090301392622498481252409873533,30506011840789780536712614140744830,34481304688683962324103680413308031,475123491568997776618755201,11151407181958173927523536506173738311996511379,3723878398533818590357076350114,25962752021863400093072132722693283,3723878398533872664346716017829,1372183347169914197693878043653101008622762,1941294314267785817954644563115,20284826335851861729320266833138860,29858074032690735905920992033543341,1633553424954927371564205739463043518436528,362693684952237913229595826,32174977212080062174387,290177470125147744106059056,1388511583789115413052684071115790445319479,11419233930313948208421985359372162892402660691,11062509097488693951017125307846814380531062103,93547479198367212617868467798583116217595251135876,33945143977044304172429,11419370059213156067468600395474165456875165140,6277865080988801893718909768070890008573789783924384470527]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 67750668114011688611415611615953453071985781822094831031179113382330336781398561017403572347593325774931595261826106319176767032939582758088792666491240876001982789938387464934748074812636971438803851249360304990011341100642226975922142989480581522549868005553343201741190286775569151794276260188962358071337168035110928879103635463348954181786211724361041584365195549534080962124071047181191488985053822773921149238124203730752441777048826170934966538233400634171846853176035551429193070275489460212745339733177312346536476605454040720394925576407703241228167556193528836994360134899619283312122516501966398118977782031667115037518024886798567859838967867972449958032257528433078459954798218151379995623663976088565949526077847546975162083871418358303942385657137694555426583971328441839394555579940757265579940507794453698409005801653990123856144758939301425431304720644227138079782191711468074028552200114012979787589012817146938440389473936106323933214220400384035124175071210796811838821957634535198931230989312336705406971177645732842582284213383183212155036467070913232121370163518101646044037213086811204479301714513323642473528091916848449422253814064828332647145248820006405570056722931313481473900404727643089150289184811823240816629909763901768864022971032889344386280718672245961665257883256245861798403881988266386629523457015447373720142569323259193220758270512723476622755104234769544079595388083483606454470977655887167506443029716870621646636925571693308765002817912191551849827683575386391743064274756185303073023739514984900001802767945803570556019047573298264424259091703667483506215348249213967546719976855183770906865718750279110376765158196561214847194659476591161126147542963603323065680991621147847496625692501681244546819941805537253464318153717005850761260231588967834273482636004701553276847936047115632915012762876676287493974587181915665843567859669499409748083540891519787290429298026146096881305535887113487950497077987830913261469734567077177334867955107746542326761861188502954121694614438011725892619845134804151599656618267720019270224770057745795429761759524674993841894319582097769609835254032512620940550023686916962457918858908948313532041029006913177809481343260450305310287375327451683789783865578543582438904144468545985151683211613498976818518161232342464855855326594426204617999944177748137945892212074936252411756860187879335455986542484352557014505055396545614642134736703831380216418790568504021590353397526618624763049142271327820590081890358379482218308163243984896476546209726449045288179082989208009471896350060573973166644449487803954759774656070230510355772960750008397467621023692105539861747994536803900509132445324500048400357286750559428501476575861964600919207202794960118302639398472978980527793977529889013616629251588074399619817733561511697834526025322472180404674663176851521054929327312978979534525022202952830277138495257274236318075361435468664999141154279567509030140735813950776168236914289459550697547724737161866398041091031713203267540680093871920359707738022614760115305819860393483341529699994261)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [170161873895335928148622100667943228942,2505875977444038076224491624074,4017553956854797967,93547479214702095782617592198272032792531612997298,2307798318193863386223118784180,307093723817705459116807861,4594082886394812086,3927605124642084535,2525689065948707438127767754427,2387032527107626839289903060670,37045295993893917234881,19960278086147424687357187027769027,297430878387744801109087941,276871021877967608932832966,291385954105702490733385417,2535609513881102575493447620298,309522645611327484350404300,459410555597559907776632525,308312390563164690628417230,259946208121428378947196625,279289021235282238562309842,291384329711228145885451989,264782796915679820830971606,454574999820965605759784663,2337507670653596717376547755736,2486073775323033812326495164121,2169124850849731419436969727706,2535609513437822187798076266203,2812711000024906160495431030492,132938216022352212992438592439810922207,3783298311641415384663353431776,3723878398533908750318340183777,2990941722028486155076035450594,9817805478959668766838805465536227,10304553583165017636569135665092324,19797929666752245540180834546456293,19960169089388443691848181800867561,80427868161551126159978609706995717866,84415876746671973370733302711711667947,169496691514600756586147933799960254188,109617440305272269612466644128948348147298585482989,128617809089700860333219428829049656055407378110194,307103759765233473282512627,760331620235728865691654615873469710571860490487502694,3179183572322485750752964515687,691534197289090749127813928426111381804905,276871612173775768615229291,2505877188731221021286993631085,691534197289090745501036469582223857686382,2139417916241367092773257385840,2228535088418015971499210839922,18256347677705395673207877080127349,3169350170737839209475057129334,2505892904176598281485359748984,2535607094701207700931704887162,1881890118967272017599482238922,691534862065506381993547226121776928298957,37488252056408372058066,461847149182795861154797524,2268180609716298314190660704213,2228535090779487476296339363798,280504588657422124186736599,6277775265501672135715363124633379962425687863231821649880,19797890041790804217986280237176795,2476177510334213606610425714653,35420883443539787683810,1328615239042711351140158763148775758895077,144236167178978112297647542906740414440,308311653576219420471171050,3783299521305050719057461843948,37340209683300512241646,299840169314225702336862192,2535609513438380704520614156273,37634727005355649112050,3763488851832612035582506211316,302263925118853128749946869,309522645737445878182713335,37634727007558166059000,25962752096817538851017276697384953,33650104048291151484922,31288920806856328878075,307103760557867022464096253,37487819466750415640575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 4224098251122062255548365170053170183159418363217700445145724480652005350792285927852325182955528397774355413529224615032540363087216246076767444162042942761255741223324646514195215297127405922358849743187657064857018407350411126466105733801428157211862785747575662119549730868238470853907742346844022968310592490888450209195644609156894979685657194856540611194933410842051136260595036631544785969435003073304604715377915679932907389587934841950801084538338522465039687863714876453670891073120093819179715170288801199300363617354778194238163184581516911638628345707788663940984960046446932936585347864023254487860168671113616010175945928579917364144908654523212541312503940620607822647473911059038993009416316212381034813173210566308879581471081499093328791304757113442995248905730642404568367701046279583610263556691880315088551019131665054205987040079075583633804816673682133219967144097682250941851512551672699715236428097203779554462514338983775550658718303550407018812226044284805566329565236842040090767695153840418760442219633799578201314804229998491227657043487224141274626758481599014150273593730368001920087295985586198888779621862677994109585615208269809060475150226589920106845717650649994982338703687686966718975347890093327149605184173104956171364301788108033930198976321038851233103119459780619035949557879688631966831634171450186900813831257254223392251285854407313570726456587255323424103882024530302344454303187493383151763120983220133890657799326681561961055281535605285569510131312795237977085913205690036908215698294498089797644395001785991628208816558393485199092827326883953116225799813765549214156106744172348537416888388429315874858927004910648205805319800063140956016064144089398370400245780381180797935854943135232977381506114552792452146960481092405524938250008437113670624411741679459617594061820110024137384454300296966484131495610366251101298930720699570322799202330935637275950571687461104711071844540337572304237823259914347992496483072263001960050655075512952357372132539811837744211076623150134739709472301964325879106306931618596447852794429134104670459939391987906644913354331794397953127864152992960030694998908957495338622247752269025869077931945600362089056659585225680616733654926380242344396339955013040346050506066718499557995927186211295241429932094330977245440249792508026880851458635757153062009908545941685219898678970788180204708698141280835963846065495011123260257037825780140218560815791996215536116013384614893725991057593956455031432465954740430412595380395651558902336587194806107361171566557546193571837955670394046306771146900260228382652858219041247067479547374459981164554431482604445166821710611720469774208711025710863403589756613783072372831774175910957289137655081698067830280044168321085930617897277437053218884825898199845003033004803250942397785957749651060083506252109126583367778267942183248861345433817208322580378564209991133909185579484887211703326059862706013919302098604948231707644349259047353227981709160913911059743407126261712782125200420748731607660307054138660055960295983960970356629997825965300519787193200900858452220108480552137025825572405104240199646341771608097279646436142172702534499267275606915307024)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [37488252021223999969280,35421784130494945859586,270825949751560991858006020,163512407106055497606972960848680130565,291385954105731089848113164,309521760077484977357625357,2535609513438380717723344640014,461844937284949654084982805,2535609513438434796092506740759,280497946928776278099269662,213351478877943934578174558548930467877,273244834859060263306500134,1339504275514120314093336072836346551310383,309521760077504764539869233,309522350535468914121021491,1393966071680778479792526036910767523633204,8276074915343749957855447611545654,28558900518836120726630940724336696,305892768649057676350330938,3486193907448908450652113344572,3723878398533872686337485445184,3644650234838854561046080100418,34683914569881133914180,19797969284462789789188843414657096,270822702007711306288633929,305892768721132859352684619,980081014338009270775059137010055346526284,3852687016578092112534046906445,3922011666748075786047642540111,3852687024548094490653291583568,3892301105805226659450063558737,32129119577628637827801841764046930,980083673118519399100934949865848626616403,3892301105805226666045254277204,1053656457583983062156214042146859813224137335150680149,980083674092193914413082402358827340208214,8028948908656068092696797700184838027505506391,84415795379334564111387180996718663768,8028959799020063963227816162058742427321309274,3367337155829698736953710188646,308303093241988962637879399,32911838045551578388585,19392311138087768353205249578047596,297423351251339651318585454,2684071627462695511148518316143,33059159596418252839028,32616690140372225726582,411052931922660649335396471,2535592586410618531096072558712,309522645683327902709422201,20771693327045110696104529946613883,26043881727983313431868122499684479,170161711735153546822488309334422460547,309522645737393088470423687,6277775265501672135715363124633376322217323968232204179596,302264220284781517737891983,309522350427382523064326296,31436620943808122165403,51426725808363923957461010062638488263453253894276514774423708,28558900509164714169720502517012640,579274657343784501690655370805927760746330578144090486994442524837,37635645818847963879590,475120244689819433395427502,47410361614598316194374061371507325014896887812799071567157427,10304672454430092307594128318240948,259945322245334287285590197,30992789678531565876379096182626486,33650104057087244507326,160191122354913103394498005236146903231,257528799204034895367739588,4413961343039824602679835324538999616962338868323808385224,302259054529800367040469195,1350403942564537838235371818403174439131344,162183666145628870042725544627421124818,37783526016212301486292,12668358687956731286584220757447906304490608854,35126762546024131369175,31731696813386354170072,309522645737428272843036889,264782354121709476276443354,309522645052762382226626779,287751354254497071139166428,272037974534283957713115357,305891440447448977056438494,20771653705709708188312410881923295,308303093242002159461669088,259946060457416992473520353,1257880076069948437562737531106,2535607094258377719380438391011,162184477422205975480976411516913457380,2387033736919700929538910525669,152878501950713003664266642183134255335,10304672454427731124352693495109864,10304702158946406058651975116921065,35049241881443711800614141754644714,76739923167067314047852628713477755262263891460169858136873195,18256159472129665618760878547146989,1372183347169597170183028954835075306658031,155537363788557407972016615822722734321,81853548186593037870064481060550849173017295067378,221259253493999756571613427,28883300218163141336404689796864244,3109852884902137712962876283125,696982702600533162113296851814684260571386,3723878398533872721526152501500,286547594045664829887879421,2535573241235889101223127455998,2297839181240535336194228263170,30911660040108546434440618560198915,33797804220431612352772,2109692848188682590625582422278,2535592586410618522291388586255,1881894954818214500703236725010,65772301927931174235626381543414872001402403690775,2416739461273719729719708129560,65771588238749276199666027033128690655446392051993,85372997568586747105407244614388655111685842847815850432600402,296216534440894433933950063204316561585255524546951615234349144416,3783299521305122776650426030437,2268149173217211279009762253158,309522645683363088960821608,1306838495002627783661404677102453683689835,40639909095752979583813981281805599537168604291507831141969204757972326768,11329998275098845255014311244633284101275261352,6277676490278799311213500906807889615928220142946571164146,37634672962157171808756,10750233357081648259455457136561832270195464695,2367221851732320216593109096953,4044403422215187133854246516971948711460350082999018848550733809588732,31288920815652421900797,156867484309427892955262709609704626686,20690494353107233696674171563153919]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 295468404691286621127986462814630217059450350656942037059226929032750248395317497538091457397707067597176962251799983144686749197875971564068835289784907861022687554246415836926313338583534861177322440242827331587069237677804171847179260137030038779139775539010664473162174686267419873797748904865763982751648614758652964097869743914625596794311441012924340889842938613808231723192263978678879804483849162274996706366628585428088073325159558373200256526365778087704759941048653153949074096482724212577306354592101557360197377340263174614027491863525706673428996911000090227436882894254183081213378456993501340914076321179730714687655628668157800338432990781493731976787113003375956976355397623725525316582157589759973360693313546389598288534350346814576820223114244696874024551994206404534411917557959600287159875854762830697968968134330545590332550355477114152504220401882932117645169653399868530563093370141254576061018728296518909091821641843701381179492773869583542803742699695585646659159846589410703989582349386909419938395810957964799334055621622629067213907201010244394275352488682506632607142574084893422833642439386644858815927598430711153639053680800836666614659930678454854066168098404399993003219261940470579008296381545819403635405856072429434514057298836790028430696916327448460873832510856277737999171292316001814264332935472519457573017355978445933806987343053481497033596493826721994504963771490224231973457913981120083941808703470233810717346865548811723774166412358435264760547476641879931534849390769322183417281935733946129909990251782970821273261196728646514020104134682007175298190811472788013150363375480963104110532255466423983048469346257582431575992902225376746896487113303276574933507449109456075182426961371933778568041634984603003837994935644492291680182430973684746274702214066869763781255735546147153460998111738985192662663827826882898690437034085990170118470612918154561936259476780360418608911061500979270547207750255460409842388973576280838654369364051443659257180022150950866031154779333823992617066558521275530430954471954638659819342814652930769947534343771326223592733532781636557993449378239095365302410701438590102988019719251707732194837560189145552407856333341098375000295841074530645393047488423167679043985677968551173486400054382237173465904185106952706409317720081344228268905923883094102792285642536155633832127301584395989916157677724424068095893811779313036653119453518804465444473591634981042264919275649520345382568044639292920824711439446816644886186229803976276232268511351805707425843790448267196112456622698248697584338124323662097711865180071053202449734548695065422636718732110319478279278659129143291741413397764987675011981989655710333217309513424717955179845815665098985325074563679590685995810977118299254766517329935905042010424083572596962306578144376715829210589173550244670924540294134679576846157133676418075266220268289990369877486247787164926442656298838910052422676885377742134685482681232140493626473058552053863581206589352476851663618676748673639039962583937832407594214256081644448354880566250012967235805973331615775529778970569453248776624177348169595019904123473867273284634405068317197562656261156696845763956092463351520861078588512680284561448047756122425109957715131603690658000523451780208444408951246369011902587727032954771963409640521942114375443694509284854041413159728860677857872777279580841813777851863018734130932395394868098097784855777586899609207124586557217543486217691272300415290740374097968296288040084773872387313994091702620282869)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [119639120253725512585563374763796568576,305893801810840989211924993,526612483334083232665978713933903787138414562183105545262622218755,302263925118853128750176772,304675871025422751275325961,276876482852898320895089162,307102579173612755871209996,305893801810869588326652430,305893801954967175353211408,280497946928776286155479569,245252951014500257569193465950643165718,297423793991242609478179351,2525699947904433569438148827672,170161873370445724566534013442869303834,379619974628471217819818523,11749085873265612410172777801162997797434375389695512720561363902390679574391778347454660485093925,696978714916436845672630346131976739396134,1747775317240073450998956097206428638157355,276871612317904150830619180,32026880723170248694550,31140950614475461434135,10973240797101630572086985925557503430237100851,766340951912530382145590620425429490476189838870846314,309522645521136743473453932,1393966071032078092166210362582073963584371,19960278077684647973487274431748980,1219710258334838891068355997659837873003383,760349160485467689933347668445948143592673519301434233,103776518652590799253406737042816103992466784689020,28558900509164714061609924083751809,2312661076399787985033593897461435545926059632142658040486607431059695357944363989246985469284109082523865708716007235000934533897197,2198810024349954320850838035439,30411600949984305500491232330715037946437680163860194238472386602725399532940156151393059894785330966761144522783852928900095]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 51209905253031256630808761847015080840271543494136181060854442004363693401320864680313145992875637769613870180292004888674192792026556633967809238056900561036149534119663228347603192646768321855216953111095928134232409826326805413455565680651249469686321813745984014929357744976704085508565924465451336265812169087333860417534378670597921557603179579580205480735830810072987289039759812544726441768328635230357713263747359952413931736465578237660442133641818279442354390631808349757750558378435528538162745192429466607121996775161053497631058319357039708128067179492522068963312156580565376996809956485564575234171793791196100051601681938380828935391358495314992875338853004905167200503875408397354652717454901638488463170141397896789758451934747179700047652903703268197639601850926190491626453736776227654866555031332373969780602905985491609247535361162432817742116051332926509684569356125868234349764181842596264089901473387960549099611908918679661810653018616120664117111786708010425810687835703519867105885516284866536355502048265052527586552914181621619298331153000563782052160344697862858110255157443469234176407893722196208490579256574996752841689450861775165161867525588552971280100142157653470865832311801577619003739978916538042793814244041218617712639562096181966136436793498350284301706942837863473328300741810505950115133117309044172072541966247403643097237851281829049594060809033323111269634558336374351596019459177149737301890265668156321549441968825741666156387992302318165027935712602320838201643816542657737057137048376205337455428143800926679049618474230437393849922225462668417794308433789829226124134362463937376342140838015713990195431504679738554028142154903825866393190244859026805111139675833496210129002628954270602479696574481346336705415259484941541412769151622182395263228442570214199861538089841454458425067829832705940245501808993542938193585071864881760635730253855575802879256502775683952069528537782171015539910872254206357716244629029121050214987717985649252885897983961160766953826428299418379116670976381741913212648253637926309003765503325955706597173238851370358981212952073961114360354364074354694951616644005415167763791996913462414437522831682881831368198179885796386839187102864994534743608053980645370868265289163088023229707771923684286513337586809533441060233738075646243626750661621912578628127203259638914059167683748549830879837345086343463888853985262430247275414161000186400843632987678115495056569126222022389058968032284938216723479905187113923675192736185716854381554985447536821227448683770477504248157458972405068150539534955874308924095681972201517546687191519200361500833203865205606378309385225873525342114385943532737797264835003400324867651802736269121388315329175300773376259249585901930228028852257329828120023820652567672924135408873290591003994691715331225171026909586900627644141504686521295020395684072758814799754843528319318787513150298143697540063198893416162629367196774649143554355033355157126400882)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [49820964825442583193135111312380388866234881453514876877970722,2971186667128732985183248456996,2208752234275322043475265461541,2535592584787088871020418604326,279289906697023172663287080,3723878399419406447471489752361,291385954213817473924832555,37783526022810445782317,83086648750900355681845256570205642031,2505867516734332337680407633200,766335836433808616182557345210467535183934344572706104,2416734624242149623488997399868,25962752096817538851017276697517373,226096285172231957805473086,379621450331966111025306946,2228535090779595582482363751764,25962682755250377431154673724071253,2832676409492885720763023695190,304677644146900954252746071,30107896884559181421912,33650104151658129169753,34535439787401395215706,275661653156333624854224219,290170534095339424681729372,30107896891158667107677,470298708078380384830758244,304677644146900954252746086,2099763938070932333387689925991,763340122917422698547966471009646399148976526576754024,34978161645170424454507,34977837320018503048556,1306838495002627783660961901197088123166062,152878501950716634426276249187449970032,119639607180137822701957342467982630259,14604345177679506323814398453489012,493268299551892628330650997,473925486438058561535352182,479970115536131707408883063,470298709051281065215925626,475134412329739581914750331,3922011667190995828582112468348,14604384811106233513545798992403837,119640661905051292370212030625057512830,119640824184120654511830176707556908416,65773149476048716942665507265016394831538848800130,119639607239563780586081959359192440195,1272156798371475146791446873760054041442372790487784837,960868641677796382086126307522557662765745860432764295,34535439787402737393032,210377886208024209373011337,3179184782133839126515875093898,89893234766345910418460086647940982112835218087309,4413967333004820464806412834741556872298597994554668785060,3922011667781435754128893975977,1257883702847407281449993215403,421294165647860074754527403885740935451182897391100778795617918385,18256020822845265656170089845235124,170161387038323221750205474529781358009,295012731564574978445974970,44998679281415807727321059177618510462358573756545808626130398,2535592586705766480248910159327,33059411797997385588192,3783299521305050683868794789345,24339961197672090489566135589969378,24339891873029890508270741239012835,278084522940494466478906852,278084522940494462720810469,278084522940494470773874150,278084522940494467552648679,2387027691404276323179166309866,276876482852898336198139371,280504588657459513487662572,309522350535453520957971949,3644649025913053013596536544750,1257893372483076767402978745839,85080896313541645765783302704748043760,10973240797101630611707111811769702385456684529,538814737303063218740044235205023798017210355414998516,1434214584138868702413669165181030004569625902062440517646650866991049752733371380303718555125,301058836456188620181380598,2268149173217211279009762811383,133602586601597102697085902503527718393,1383056430065777008668739147577054138605050,309522645737439278428790267,30505942512520507894598563736067580,34387865826016434920958,2535592586705640326683054874111]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5078390388825373678557992869742019958586412940893458707482207794218624835779692147787082489186108837076278027492482800053014897275390748207805191726714860046260354939598057175106912305762291221130393918283029918976624537334604300359333474899624639077027503078045641512430468870160106216600913163407083358083416354235974899248777319722632075115009508944575467527643577935113371360789868159921267585679969478924184540305858333332038781953587252465849233368773512819027582429193739103977808290179279012862474850878749772547949211405136003811634954454877927429715591738349051179609084200788071001921472326120279883911591041595748874205342280556482018904104705083712709472329442395255809070264821872835560219818413818431681717369204423022263078766125103971904237159668255620850438742430232827880045662271160835563987060689715869185757996709334391890157538138611660106868822623453552385740726272918726952539451113308413138904364471779136024751945700032006982866629530346686498822793600212762626154170275980151633650598849718758515346394050416592525874120803206775070997108147802382948029260760420336882027771545024720720076518228715702402316113844320639955021224077116112883288221762134610539745703984123821405338347559225879868953564093975922181826305126193951580261728161391568703017487198104701978651951258090413190622506581472716619493220757678099891435715945881834345188317365553956550040329153059059345134206946896227999637170455880501696915582628696023537832140665515060970841499549341484512873732815563349440662523459616473645628699226915662283692424711448602879981335482862023495923388075582015120866644452411001313737234143263970416044548974889730314722295516621881137904462237779424935498568517753163621805769567487646503051267458620117572981375016527192880075923180834054647183901710747075216436686037404915512129832029225342720984579036237123557102156678694573315210482234023820126828608449351135476602584258049899749764222927254497451836566830701576618853100950518993098246562798564081542975351544124398723832076784216954724208999357813072891080825996150749017438088773662938626536304648014640358898379266598101480678292385951614853327004409213588987381623292897216451890501437673400605810901840940274053142922200797398145350992023083327907364276431739959098740236487526254864642005894213582141478704794275831095735939105682259708405677119112435969539909920808894875552634718770980294899290559191879196608636729420144731097195055796238620359297737263511746453519262571743414008019433742159747551061050235207748428193228034207181171819265464952179028242454627552488096397030577567208577488379210647565836614696111731649343107468260602347406098409808958768132273883202559360810714592274173164541451592845561371467662769352477295447273867883963422281985149066468795962552706637326213796909103816578367961081927992188844245835880457518391310497371100389247730069329882581084976368564295691133266208531121245673163844039527887098149015471857441787111185594436213316845422559577545842490791776975401761840043157609882778976320338419386450918607831811961261939750055914859860228526811133792430250290769408483039598097103022987440061)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [152877447324839575794140386461275004418,119638795695550515804795651717458959876,119638795695565026456982449139681992197,3783299521305122719464814517767,20284846164661568042922043758976520,170161711735151128233195573495237058057,22888965197833552518206972987129595309134590681323852822670684027423884394200243674639,30505942512520507678364206554193425,33945864616759575322133,36454369571821546249761,1812561847628342134795824012922,305893801954967175353212543,309521760077504773130821480,6277841114919443716877245709698742862036528921738767933289,34536232493508411924332,212686865177129276496447943445840830319,2080055731869835063316160683557780145872754,64482802996219971009234838749743340088702377796404595613540220,1393956765138023519500501265801823294070655,305893211515041628571705218,10750222466051739950352035521141957139441000327,5709682305021128614982271691762444252172263304,119639607180135402784030531391344320394,2505873561068372577631417802637,20203548128917243413118398907424658,496999830599416669095117258164345222969091168989122576005582069660,64482802996219972035335932492493435635477141685019236147109802,297428516934256602317954988,170161873905285388086718302357649235892,37635807906652298551221,406213244093423620266139574,301056475002658631892737975,20771039610068195556214159204556733,170161711646008562710403789893223980992,301056917670473209688498114,32174923050122514112455,270832296386538385075478472,291385511113556176290848713,309522645683349901532929994,20771653708128592628968845131521997,19148892559436278196873799185080273,11017815072221958190938535887656943785468141522,278086146560290304206446547,2109667457499555471868984696788,257527765808051205059518421,31437053287174132047831,9679683231406486246231710263339934069735170008,2693845784153945568554172948442,2832481768008691151386056269788,170161387176995477216498283570760654814,51426725808363923957461006074954500909914561002480960103423967,89162127092199141685646862813358008248322995167202,152211778572318248886776873872187334630,1246945478032118437290962357460078964645871,2693815559385141724338364522481,119638795695550515804687576325813870580,281713513648315030308528117,153541249927301802122154667240429592566,20041140299283315804058654535720953,217629966953473944232959995,721435217399425697051450965412115855549923258476699647]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2823472069611650415405314511757154009410116206778952353467920258325726487460118561446619497493016187211492082848844301136515629079058651739451685643986567034628345079632125071983493379703840510638082019078929795945366440097310349803308352658087568015173038326681166691191246904783666875692623211099979658152505142838915785772156037674127624296510390390146516864795997053368954377364344551858406917303137959807900734656879104557144303941322285582401323827794583468034568492637234744324894945791391937031780454783935315836985467087821807813588799081174381556359661878718798072270815474284817272235530583507125320386226126220124729592914654657542536296558675400132858111159790914248459590615793282015960854677937102886349050911453007207796326109047349210172056129226661887632555322855965739560481084573973515366505217702020672267704539388291934721375658685254856817615736408147019847787666937872874049468534946433167483610149662897635296152473827599537673541951960625466286597386861347241627355598796329653860569552473972489925509460144030955289920023176385586483921150616077948281066506508048327419433254611544290882295566068129281409629247908650765406282801970744347018001783497625285651613740438666241710393860405090827305580058814435074424669312923940226730297064841497701653486462780079047111327845530003691813826592531874050694056056600530111626164906135737354429263299798468471481057250281776742590782858275615841438084050954742169788560470103120646213802213486916074119387837483991327636217969879122139210259344329403414051618369022413645666328256410400519334225608438313355447112431374044240644400757959932545635410908336285215398649567054119460726128230416984784920134376277138513050250456116932193720841639065215269276166356080178511790166225339646551678690776302589120906844087502894140811845165948007827577887495158327335895183577513917791973652809851022872548766581001853674309884570367808749150269093936593749537319962453155191294974242954096001219981662235605769749593373419931609308873889217253896445803668430790273969616994389590639202909988180780171643867422215134476730261595747386173104522617026123808987199327077804273874384473981234989857386000766232114414253329092404943457437143130158743590419563467769977955794084289271309719063562561438221392154654948774695557579899304069963891661793919934860795045421339785774044723348151981543592179001220843464060305835760292937672464123828002707902002734508950825536963743465770517833162071344894267787459169641720906045955060055458322510797834602595999679039617153354721195735441023367339895973397401372690564521574613738588718281018165472026650066837420940898594232236476016177105928996327766224557284424662165189102349102322188847916579236707867184827068867069724442681413939057190984764125554773596608372173864113000553941420362049257428579561089618128620752646265200898554200009660353486133318323077372991302607595864000618129376518754627347086344920989636039046110586370648251564880575910446889578217968467444545999974323407212461813037758679927681412633076583214992663613522311297154486207658525266449661484921820907132975006)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [119639607190034087985493107804277973015,1263271719511053698690475646754448039387162,84416120086082913803378940003683934238,10385851615280202795499763614621738,696973397761173752458366480077894745858093,1246945478032187793364790638654289115488335,1176157437789950729546460656189249169268817,2287990063768978781201242529874,2515783127044032684985438314596,2367224277700688978851669876837,232139881090439204602028134,20771544752475598653876804341342311,20771524945434970087792405955354728,308311357419375963055726698,308311358410178876193513579,308311358338121282155585644,305893211082612483206815853,305893211514958047434383470,252695161906838642617884783,766338758946249090283011886226752513681702640621461616,272039155612293426824487025,217632771164993860713193586,20771693325828362484002992701055091,156199705988202321730347541808031604852,20771713100229026938299085676486773,20771713129242803887192416840196214,25680462072496139051128,170161711586566884215633483151437340793,170161873370445724566533971649884725370,1372183342301155329445571089260389067432059,156867971265543506917218792037714370685,20528066682575227219872208423362686,170160332352994812478332058976283926656,766340951377111048225634176886287334287419016568119426,170159439808130008033274786912512123011,49820572410802054006016558889561519138206750988845720470986884,20771713057915590234118936826880133,93547479383480820222859006435377359082495107801223,170161873370445724566533971649884725384,305893211316799663830081673,170160494612300655911474288045544054922,20771693325828362484002992701055115,305893211316799663830081678,93546141333346325454062874420343445510468465729679,37488251812312495726736,170161711487537726734990824842781663377,281711300039026185162334354,1393953442473603002982137905706659393183891,170161711735163216163099962109192708244,170161873746783122843936517932199846038,1393946130421413291802846578762171192844439,121638966623127652578965293071280513176,1393964742534358035231750112645102693916843,766334009289055006860246095602063998217043570708455597,736399897370296768873580432945693437349658908778176693,136260474646092411353457227679739289782,170161874024156650062336333960065982693,20528096412484591191202863882313962,2307798319964750817308630982891,6130718568842404510864168475179460522307003806858438156527,6277865060162269746390657558871042085617522964537552052465,149552998032470897078332122884006879482,93547390327541225785480797438860161699198271103228,36750094003724708782333,499305107032317927720132871,1393946130907993045838686178073861280112908,15173054945381439290941269826216213,11062421990519836482704572960341127273557664023,24339693802623604847426757378580816,15543226250494921244336871128579932537467048978387464015577624143029242192275530588614,290412900898359606424964921365515777075187930041542102101652658076096284893672,7578575097493887413552126521944984914472256829698005772930410073046088469278617033866574617065162442992951807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 45604934986915411644474506675035582611777968246548620727604956156662012432381555311886224302907010306016902586352565737487649745135148226653959052294633753994981397383158306353726160435198835698676789635281243823699972028291703067707071535710606068613433153202151110739172165063107023506880327179701378802198665569847804490434487056434849250951747554080547243494448638827020519553365123508877043783134054484669897839358973324908079368555978655423219202555376225270054183974392158372836525445677338279932846418443555196931635102420901382030955453684832690564147948649092897166713651934067894958012414103214570281426520251200804074624738513180944583283113880639369314846616542853961340903954100334007780147310350808322154038046825152309507025442052236374510644124425843553983502835163252739634001392983243669751828249659130012313076089961782508228459158381333828401639202647950205937752587536177687372279222063296081891368622562253255161110409697945093335697773297982538740904690254504017344594282032945079447273323572981392243578859290458366751191853047084037836456832333958405185984759446432666349836394457993279785360543988086720206043685058100821873265573184389039450593636916268256611711824882964877066118132652910753924317260601419268572815193813942531363712531700956716607484265587989759468575725523950330804550434810013004698684842368620421199937177231462039347548431090918519042059949537224767612537480689302673927236526313435314742391780213945640578153229932406461896252822716385127229376560925958367418984987531981216188477326370509558256181807887578056817049021596263523663545188115946149580132883800566354440709663714866356746596612049640605425502665443972329252567884878050247570422209172623694755273888677828685074939856961453157213227481856931715944146343845419747395001271025548413812366988708235950919129591656682647386760375954214005972351022125628308394266835736875114083877537582975569228537803469462536613895518150379727552531623472645409371605134213626005083763476035713808838970245810325278207282024841939318718416339308156790922754433971916388138946927723572382399669212999002202233921446952342271518666622321747765641184811938048958240978884947510267503325988758066583486411778936948343403242502680330477036250391282743524032206847793391306845638537290090565728743282944096932717139662404363789681358254734154568680326633220594002141647976347931532938017658426609681507793974677165800705535207612607478089756419227052165862216012250749973429350939801193567077233358587335666681121320451574419271316673889807846852704508025292081713955086459888078719307145519683652123561379755594533981858895721277319142765050349891506841443679317278736768259871709890392377684431071999811814477612775246156309211733767865711778501201218443857810576836523797300886409840868518886151051260966312523471397621970616848874062664164411316788445332288590183431200111439518074678723672082617159983207250442504038561461791239480202886288223267168022860238257494799247984767270461588233712887370645700850845474380861949889401738195671898942698616601068808028117820411691683814788070303351472361252486043132671011894388134567503375715238742342306425938566223451718813154025073317594652698137795409435737217865)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [15543226250495252555128046363991219551513239877267276208991456297817951389546904986163,766340949726839568651203315288235047669250660550747126,682521272662747365462549354003300245291566817457742841,15543226269498576793978177412026584354268639787824733873753841188357218983028659758079]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 433432156507142864043979390084895289786025193674690391006747592735347302578122694533748233061078757310434890716960199614772635578197663544118310678748443439152633979323990876558236325608920643100042586226749435282499146833314051231991514994563903360658677982528645730231753180602884209831691844118618100980710614771778721898492478643074921093831044120093177870739535192494539326697859839659342859812438392824316938237707041954734335970674884810405144581552800330657385353825266469494452282699265909957453253104977468409373050102421187630111257983012848597166978890421776959201032272471990713769809346798524484463306839897736147371490141966500669548422848353153507913100739342136820368115426110697923967703628803362426187707012712006812906591181847066490607984328269957970396148065240704028610648362292340902358183181073783207488224824044842589680484264738460302169219652484525055879129421268748959101166772236113060640398042143953810333890628399897621674560164663907570236349462005763853293134006857600229469016659550355727600923178634082769884436881493126517118537314865861843163891194765524163406099917663769173822186853804083413178741896477233659908655299599944346524382719851648483171852007245324863063459767476532225057013589505842512816261399134600689785332329910352225381161290343860405320485759912794315711819595034387632680515806274687834983348363620827072351622341762731714501225054223467546182412483389940826742543642338629220992593819498115891052517436868782675029369739669405917315210029381137990956524410327500249174687080175744632903489048080486082376465536846822811985549918168374512147771660634164062453461862868741024005194658078538451515976182632962135178424981709124394264476467831389712667146056363499602994712392857132557768165123429374024977455449362079343512327667820662977069864403891015687985043352074854640926611368283155002790234459912997780502167976842699436726880751497469930114055906108121901393315851568871986458117561434137263344872971793644027151777182615194435705545835993481749123373983914580361726142963370857144636062476665799087381511136482577659691330842273405627384664783394099457288721888313276637920304281046047791446343065117081452915175772093724214838503095317436398179505040738089760355874910689470756711272039473385583738142252454971903602671844171158591561779860208846232087853612964209666918526045107314775853870635037606495918338905412209613860116014211209763982973231185895526611561310269259254025132440595472681875111436129711508229305856331846597877925356647905778012411901527742790900805050095209847263313233399828020585997708075212130496001287591966275771755668005161674648761119345079462929961435010982813500037724482177279740774775404614985489242294131808805068976284980270447129800410075698567852343718227330282941184191173776064038237788566818381534207453282452108)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [54640307397296633764956562338345265728545440350325467825448116,2297839181240535307601554089141,766317930942236244044616780166243745354209950545388726,6277676490278799311213500662517751604918783111459163251895,1350392643720856141271557218945399378289855,28558900504329010891244407591281858,766317930942236244044616780158997127204942819211093189,24339693802623604847426757379138758,3451189148238784635367592754181373362593603727536319503698359172474186,85080896392756504340557594810496361804,6277676490278799311213500663102061721313193899061469422928,20771693325834560644204519627564370,2109692848188520445645028599271,51427510455061044281558520982308369584359944931329759519876585,28272761586082584618517339000715732855542692215735241364744691601158088170,6277772272346318882026186643298562019130149495387431282155,766317930942236244044616780092497351770222117727938029,3451243450491827053595130647655617481545892277398379404878139148379630,19311161739785215007065263740429811,766317930942236244044616780092497351770222118533244404,32765309057825340237301,51426725808363923957461006074710676133389521789954008867055094,3723869935610143257401710388727,1257898210547538438770956183032,10304583307029899939650846805992953,28272424613077719887170267085075504849174773914502875543962973196876948986,11419359170842434639710266528836493811069363707,42186924860732164653436595422099173238455797888413647249186412431015847421,2367219434618604701106000504318,276871021787893417362171391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 18829116892996519733559158306395766308666960693185031889549158017238000748400325124421092973985458391135674755737024051125719461643470001375481246443308286321521312400498167280531075877524687736630498309827273071922317804895148807687747675103677154716180379614503703541049709290069198486523449362904267987152711201890248249515968418966192219588133151693390840620981136080721326921109864390463089323703008310637401477263613302902758784832161535032905204652006813396466893205881527771158283539882799241128050734891968375917294204401865672683136080836536791887471647575816364219411327458326552057806177171055948079184277266524013047732335923045725184775716746602737800797577226746734701622694410025506958477727722001400394247576847496590168735523304011580188816665770994097298533514398520771957949981330091336139642095371771449965658063586414385433012300950060836337829460723482581254405147645204670979574695289851779316096772372299313430291600514789244099548392923451812038537829071206119441763187281195763686635909880065553246279820501305907216722324487852461421710847836096218854757713085170185637368040689555569689792664524061361658840092000913389387991537506511649619158904920480042083164276052226704360328821058535208402934138020817173317490953524985299548101239334944377917089996833708219204498954161516973715416941928471356405638517051084021113523001016653937858131012490033720695739512099500991692898926264008549391875984375895703842133066080395608611740333309141074546963031392745100226979385705754334888466042113390353153295950158116158673201593838652855610104809899027545343667680233489196273439264624001189965616875754105177491919485017773291999115842979079797283201990022391760089258520192141214745808279320861410475994754149379438864192385709757553169518441001360954370655870535047795459933504071280879577534781068311264435719997556596861494900761292975025262723769598758187257039386442692385878820803452892610797101713993984752689584579696977152347377630966910472745006093879578445229678315481883765592396523997771916797186143133626655927941794713874732965442493639965936638697770961329978516521724354704499013827035331613948332770401483546880877038112525356798071301582755470142075365022393484556145738603428938980968141007933951698614722939559062290517477830128188323453349763595361571668187088055302720047581223947343723406909852942384997245960324311893551129870793782441342420357661070449818822696827184960343769768198558076517584479528952508620435454398591583417092636211891912301488432449985606622619511063220459344369824411647503745662203576798807424140212884572485783977278488673882290662971367097805961379274338080082920407749482114305307470720220268183761119253918662735915314447501206466033679014260989718611620364453274597656441438087756716980123888354784704192258329516501892045512592809931694134411833705516481883064620945641197415071788820811120592999405890734905179658522157675869)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [33797732151842458150400,6277676490278799311213500663131772283879410547341017392644,766317930942236244044616780092497351770222118533244422,51426725808363923957460997427345312202726585037531727018829319,6277676490278799311213500662517738305701659595024259393032,51426725808363923957460997432375775684165697953330143813346825,42186924860732164653436595422099178686296089546073473073307358191076419083,3451189148238784635367591861993667091146441235476473620212258408670735,4314012754481924484411781934414107597346276221565935365954555385652752,273225232685795270701220724067405726225422671335898793191840672340941558294037,4314012754481924484411781934414107592316208938971375158470624383247894,766317930942236244044616780092498975209812391535486487,1897366485656158759170904097166896917909331039705478052855402380104730394231744026,3451282942601202762540142366915998855929444029703364836357041424344619,3451189148238784635367592441970943242676022096430769475702260163847756,28272141502372123732931317284626103158942583462257831028231741804330788583,3451189148238784635367592441970943241620871325541039490742726123497298,3451189148238784635367592441970943241620940656228311291969035377223673,104453772075313112576113348988265435131965257668334921292680984859672730155353973373709505755794417663]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 906279773493545381390789874882395116120645478774014742208599897548683223868298847021203514574736373893531926662323906814903746930605958716636302271911309066197380958277055781863832049166147924099473652691678265123322702796084219345719529504979393463653660540879789057462836113849404856667028252543499803064026021944778414771837473816714768142809269454370295337865404930452354416466645194997516500250293904115682593764025781601797292989109602038953264448631170712976875390087734672540085961431637769565808926739070359897189076676907931372351951316137717552649581829802575168548643023404252202131753490159061974055457113293876934961792729159223085536887929267821874629177736933795958152437069583429146403941141570866371997304567444235101331252603597493811968244760336606717535734611007661780567487622692275114641759833469398361598325008903369096134443807714766905222017054195501090109441270463504342318693556097686077187648763407217356423162498875712858822395077329980890309710231056343187897350726379910947881548677494763800739921115484405391066862326943266317109048674889895883143604053672233008348568844435639759739043928287065687597336522793856870827564813633190015655277774323112364933574712815850403442935233204261769381323421361849843546909305647134814785692255822298382384446538762775540740901731143887253310968519201314824858535680350624319491407739848240681209287536603848262061755516393077969508397761826816558389398148980371683421051781206654500012008791724003568924289360260947291135230143157192557275572478295720400623112352560035013291371773220941989479429843179402171924707064413728688586409407324622644903579384008952597430700419106503057642040784318764674423672959889191952603367556758620414311207723051753497512428949738088705283349599120343423059433786647665665900334516587366524059893781241003961783067392755240372894196993252529259925484146619588583290520152668974918995299850570074523305818228501579341034173576537660888860887145738838724566905426067605490018888703182695840587298933893199104498759987461250893500357913284406444022567425650488036563691914979125937843536983657498340841149462239000184002374973059078372934636626236293237106087264525877038620806829994013235577661127466599964895222513794032522849691063503552422054906123649711221927216740490680557498081405071467279580080090703484374625090850404141914005090662153004830461172351323930482381640256791825157001710609846744963150680508364088836647633170805617592005806846655893134250723313819264388705445514495945963635975381098383454254435658527803801480445968207647316288900048686344367817398253738976593913798612045477083504494976408013923187919394313381229246477560716007584442251536070719813411501938248814903500613764047646023639708863912460090417125117057929693173281196440052372263928483428552339946147039687709659220130739331439692639861040457496437980876903523025328)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93544669304472197759352634288634930636013442083021]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 206 s12 10240 (Replay.Compact.unpack 206 10240 297216085199020222817104480865845308593956923612815426211797202057326024365918830564633234323373159520597554893071706324918854308421787509593342037566221411632812145198253324660951840969891217193086148983714025162338631523769312943535551812970782805348402908162487000263008989840200155552691878784286814329513357449153453020087924323668590961047876738044697699188819606955424481880904088056504021245199535905345669920950693789048775360620390431825120969151831388240520476769588686438874953602979298343099921496109566211550435714493471599956805887977400230056713271228886210005486780052642559770452994916533911786580898171561336055465839682571753499901172858299193513765255033495938641606005965725123948514032525306697247103776220664480963572080253746258295807289811263684431563495794798010500657958570657624771788685241258136790386955952999829001059322253675993246746206947348733238544888785383477202488327915831094791379006249637139846273390369285899856917968479908582218134835411413380698981774208898771887861769838328540416839382336499374478708633994865382249785361104697046544421880724437799680079985636109218193720043822908605)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430842676350187894338513522741856511417810166859434284810240 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10445
  rw [show get s13 10445 = 115792089237316195430842676350187894338513522741856511417810166859434284810240 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit2 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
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
  have bit10 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 90 = false := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430842676350187894338513522741856511417810166859434284810240 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430842676350187894338513522741856511417810166859434284810240 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430842676350187894338513522741856511417810166859434284810240 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430842676350187894338513522741856511417810166859434284810240 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
