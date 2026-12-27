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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (leaf 39034206347267))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605864921497911300)))) (.fork (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))) (.fork (.fork (leaf 92919001325701) (leaf 110511187370117)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 7379454313395251101828))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (.fork (leaf 41234571812867) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 24740957888517))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 42334217805837) (.fork (leaf 112709673787525) (leaf 7527046286980976582794))) (.fork (.fork (leaf 7527046286980775231620) (leaf 25840603766799)) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))) (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (.fork (leaf 1220629) (leaf 15944596496403)) (.fork (leaf 15944596496389) (leaf 46731190542357))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (leaf 117110136283283))) (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 1237015)) (.fork (leaf 47830836387863) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))))) (.fork (.fork (.fork (.fork (leaf 100615985488019) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 119307280507029) (leaf 101715631349911))) (.fork (.fork (leaf 119309428007063) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (leaf 102815008776339)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 51129237069845))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))))) (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374)) (.fork (leaf 122606218076311) (leaf 122608365592727)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470673)) (.fork (leaf 35736342749213) (leaf 53328528793629))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (leaf 53330676293663))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 53328528777241) (leaf 35736342732817)))) (.fork (.fork (.fork (leaf 53328528777233) (leaf 53330676293661)) (.fork (leaf 35736342700049) (leaf 53330676293657))) (.fork (.fork (leaf 53330676293649) (leaf 88521357598865)) (.fork (leaf 123705863954585) (leaf 123705863954577))))) (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 8265006124671624773776)) (.fork (leaf 8265006124671490523280) (leaf 1335331))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 91820295217283) (leaf 94019318472835)))) (.fork (.fork (.fork (leaf 94019452690563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))) (.fork (.fork (leaf 1351717) (leaf 55528357404707)) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99517145063587) (.fork (leaf 125905424130211) (leaf 125906229436579))) (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))))) (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177)))) (.fork (.fork (.fork (leaf 101716705222823) (leaf 97318121824393)) (.fork (leaf 128105521160359) (leaf 128104447402121))) (.fork (.fork (leaf 97318121808009) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 58827026571307))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 102816082665643)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 90671650296583557193433100))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915728511147))))) (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 130304812884139)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524510375) (leaf 131403519221927)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605713) (leaf 62126769446957)))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (.fork (leaf 132503030849681) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 133602945179827))))) (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (.fork (leaf 103916265447589) (leaf 103916265447573)) (.fork (leaf 134702859493557) (leaf 103915996881045))) (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 9002839869819446395028) (leaf 1499191))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407757334) (leaf 135801968320663))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 66524816023577))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))))) (.fork (.fork (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 1531963)))) (.fork (.fork (.fork (leaf 105016045559979) (leaf 105016045559963)) (.fork (leaf 103916399583387) (leaf 9224227823600260169882))) (.fork (.fork (leaf 1548349) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68723570745373) (.fork (leaf 103916399665325) (leaf 139100906021045))) (.fork (.fork (leaf 139100906021037) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))))) (.fork (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (leaf 96718788228420168508112928)))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (leaf 125907840311429))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 4899528711) (leaf 5839052807)) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))))) (.fork (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 57729259986953) (leaf 114912455614661)))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772278987)) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (.fork (leaf 15772246155) (leaf 70730204155725631133859978)) (.fork (leaf 1679437) (leaf 51132727140427))))) (.fork (.fork (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 130305886871749) (leaf 130306960629963)) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 132506252353741) (leaf 123709085556881))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 1728595)) (.fork (leaf 63228026200147) (leaf 133605092925651))) (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605092909203) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632852)) (.fork (leaf 119311307530437) (leaf 121510330785989))) (.fork (.fork (leaf 117112149942421) (leaf 119311307415701)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 122610110881991))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526426882073) (leaf 66526963769429))) (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391))) (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)) (.fork (leaf 9150593986187843141784) (leaf 52233044189259))) (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733373595) (leaf 122610245066955)))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (.fork (leaf 53332555702301) (leaf 68725987057693)) (.fork (leaf 68725718556701) (leaf 68725718491165))) (.fork (.fork (leaf 123709890978005) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701)))) (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 69825498701911) (leaf 69825498701855)) (.fork (leaf 69825364451359) (leaf 69825364418591))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875))) (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 9371954918371161194702))) (.fork (.fork (leaf 8265145767599913156766) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))))) (.fork (.fork (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929469984315408416) (leaf 123710025212065)) (.fork (leaf 9445746397716005191888) (leaf 9445746397716005191840)))) (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 133606435217571))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)))) (.fork (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))) (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608659625) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 8855486620552901755048))))) (.fork (.fork (.fork (.fork (leaf 61030211084363) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68727060930661)) (.fork (leaf 62129722662957) (leaf 68727060930605))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 9298240007368016167084))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438324271))) (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9372022478413690945710) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107185) (leaf 132507057660081))) (.fork (.fork (leaf 9445818464107210014928) (leaf 8892402629997261095088)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))))) (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947)))) (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (leaf 66528306159717))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 139104933028083))))) (.fork (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543)))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448)) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 69827243696235)))) (.fork (.fork (.fork (leaf 69827243696219) (leaf 140204713140467)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 2089087)))) (.fork (.fork (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))))) (.fork (.fork (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743041) (leaf 70927023611969))) (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (.fork (leaf 3211529) (leaf 3375377)) (.fork (leaf 3457297) (leaf 3424537))) (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3391773)))) (.fork (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (leaf 3359007))) (.fork (.fork (leaf 3408159) (leaf 3490079)) (.fork (leaf 3178789) (leaf 3326247))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3195179) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3522861) (leaf 3359023)))) (.fork (.fork (.fork (leaf 3408175) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3359031))) (.fork (.fork (leaf 3326265) (leaf 3350935)) (.fork (leaf 3375425) (leaf 3408193))))) (.fork (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3227973)) (.fork (leaf 3162439) (leaf 3211591)))) (.fork (.fork (.fork (leaf 3227975) (leaf 3293511)) (.fork (leaf 3342663) (leaf 3195211))) (.fork (.fork (leaf 3244363) (leaf 3260747)) (.fork (leaf 3178833) (leaf 3211601))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3359067))) (.fork (.fork (leaf 3211615) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163)))) (.fork (.fork (.fork (leaf 3408225) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3178857)) (.fork (leaf 3309929) (leaf 3539307))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3375481)))) (.fork (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3506553))) (.fork (.fork (leaf 3539321) (leaf 3187075)) (.fork (leaf 3219847) (leaf 3375485))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707)))) (.fork (.fork (.fork (leaf 3408255) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 90119)) (.fork (leaf 1138695) (leaf 1105931))))) (.fork (.fork (.fork (.fork (leaf 9663807495) (leaf 9664782352)) (.fork (leaf 10200743943) (leaf 10201653272))) (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 647175) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (leaf 15033171975))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 9664815120)) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (.fork (leaf 10603446283) (leaf 10604339230)) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 1138767) (leaf 1695883)))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 15033171979) (leaf 15033524320))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496)))) (.fork (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 13892714512) (leaf 116557896908816))) (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))))) (.fork (.fork (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736)))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 95668115193886))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10603847710) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (leaf 136350046027806)))) (.fork (.fork (.fork (leaf 138549069316126) (leaf 139648580960286)) (.fork (leaf 95668786282536) (leaf 11274936360))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 123156577386536) (leaf 125355600674856))))) (.fork (.fork (.fork (.fork (leaf 131952670539816) (leaf 136350717116456)) (.fork (leaf 138549740404776) (leaf 139649252048936))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (leaf 123156980039726)))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16107044943))) (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615)))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (leaf 123159530176596))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836))))) (.fork (.fork (.fork (.fork (leaf 139652204838996) (leaf 125359358771296)) (.fork (leaf 131956428636256) (leaf 136354475212896))) (.fork (.fork (leaf 138553498501216) (leaf 139653010145376)) (.fork (leaf 131956697071716) (leaf 136354743648356)))) (.fork (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 13, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),(m.upC 15 0 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩,⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 18, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [21, 31, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 17] (by decide)),(m.upC 25 1 [27, 29, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 57] (by decide)),(m.upC 25 1 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩,⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨⟨(m.bitC 14 1 (by decide)),(m.bitC 14 4 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 20 1 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 26 0 (by decide))⟩⟩,⟨⟨(m.bitC 27 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 51 0 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 4 0 (by decide))⟩,⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩,⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩,⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩,⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩,⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩,⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,310099059052557,327691245096974,362875617185807,327692318838801,362876690927634,362878838411283,433247582588948,433251877556245,50583172648984,59379265671193,332092513292314,340888606314523,340889143185436,464034445496349,393666775060510,464035519238175,94567933251616,94568470122529,367281180872738,376077273894947,376077810765860,499223113076773,499224186818598,19596021799,23354118184,27649085481,55572729899,57720213548,62015180845,53959954478,57720410159,62015377456,62015639601,57718050866,62013018163,230919187501109,178140479787062,230921334984759,230917037920312,459649822396473,477242008440890,512426380529723,477244156055613,459649820430398,512430675628095,477242006474816,512426378563649,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,63089119304,63089512521,63086891082,34536232497912903700556,204530908565581,239715280654414,178141553659983,239718501879888,459650896138321,521223547293778,521227842523219,486039173369940,521223545458773,21745864791,25503961177,29798928475,21206896733,56109797471,59867893857,64162861155,55570829413,32174977212080062009446,208931102888039,195736424386664,490440443531369,543217001664618,477245765029995,490439906529388,472846644777069,490439904563310,543216462696559,208932176760944,490441517404273,486042931925106,490440980271219,490440978436212,481642737930357,34536448719079703908470,244119770468471,512434434576504,525629111111801,543221297156218,512434432610427,525628574109820,543222907768957,525628572143742,543220758188159,244120844341376,525630184984705,521231599505538,525629647851651,552019000922244,525629646016645,516831405510790,31947657351,33021399176,33021464713,31946543243,31945494668,33020809357,33020285070,66311590031,67385331856,65774129297,65773605010,65772556435,67385397396,66311000213,66310475926,66309427351,67384742040,67384217753,67383169178,60941766811,60940718236,302267762492004626020765853,274910391472286,266113224183967,266113223659680,274909317206177,274909316681890,556419732115619,547622564827300,547622564303013,547622563254438,556418657849511,538822176313512,538822175264937,538817880297642,279308438048939,266113760596140,279307900653741,279307900129454,560817778692271,547623101763760,547623101239473,547623100190898,560817241297075,560817240772788,560817239724213,543220758712502,543216463745207,279309511921848,274910928015545,274910927491258,279308974526651,279308974002364,560818852565181,556420267086014,560818315169983,560818314645696,560818313597121,552017925607618,552013630640323,4107749085576597701,25962752060549764190503218990452935,3723878398533908715133967536329,290175846595386507745562827,35421892403824187412686,2416744297419774144179768430799,295012731564574974149791953,25962752021863695240977312612389074,311907879299243541086212308,23909610725211147210965,2416152791,4026765529,6174249178,10469216475,36780085469,38390698207,40538181857,44833149155,3490025701,4026896615,7248122089,11543089387,37853958381,38390829295,41612054769,45907022067,402469848453364,411265941475573,398071264547062,398071264022775,411266478346488,402469311058169,402469310533882,411265404080379,411265403556092,391704363136410020340699389,31289353326164871090430,394124871286943072905269503,33945864629959086248192,200133935993089,472847183614210,481643276636419,468448598135044,472846644646149,235322603573510,508035851194631,516831944216840,503637265715465,508035312226570,516831405248779,25962752060549764190503219527389453,37635807919851809476880,257527913381994995692802322,2079965361398734984301899256084,3179184782133857213496648732951,110876397849,20203726429766389912307142815322399,295012141304800008190693664,114094936353,4209126706414113260082641113378,461828554846805744978694436,473913975381508598435877157,2476177510334555939557612818726,494455678061052546466844968,295012731600610359648588074,2060145022143449308805405741355,2476152119350389026210031046957,116241895726,116243075376,301056917940763964056211762,2060145021258005580073207730483,291385511383846930658562357,36750364204313750999351,461828554846805749273661753,295010370147117758516138299,278084965896596592349352253,31288614639056880046399,291386101679666085457367361,102823137603,2416750342639168027681126224197,102286266694,113023684935,110874038600,297423793991242605182685514,308311653576219430940381516,28042366043830084112718,229723062631056051436032335,301057360662582140735721811,30550979072081988686166,102284431703,3773395991840173693419877044568,696981374102783336584288512231770890441049,15416443854579744614076152982016346,110337495387,478750269027835068952154460,102285480286,3819501137640591712,295004909280271238586569059,301050571450086497807700324,308304126367774272855937381,2525627403204806843238224007526,2198811231504886504404969623911,113022505320,2535609513438380717716632736105,37783417958417406103915,309521760131528172886528364,3783299521305122794240196153709,105505984882,20771653705709708188292620749050229,67797605706495997883648211980384342393,309522645683378482124132730,299846663739403247293075835,2535602259293131225968621687165,680645826161727554313344698854611398824320,20771653687573164220604610439745922,27009186215327559356803,3723877189608053071708579172741,170161387157184808187556202357419348365,102823268750,461828407236833154376339856,3763492480381354750471275680147,309522645521242297663721880,10304702164991478401066422056653209,111948763546,301056475002715806500065693,309522645683343297752043934,3783299521305032704646872273311,10304702166201142054406405964435875,20771653702081897369456455469699499,37783526058004213338541,102286004655,3773395998924588214412358717872,111950074289,3793203041324257920268678074803,2535592586410618522293267632564,309522645737421677652578741,2535602259293131203978389131702,3525801946881099906468214346167,3525797111177821447951515521464,37634727005355653271993,114095002042,295012731672674566863458747,3723878399419406515654096589244,308303240906033340366393790,2357267556681259363553881133503,1881880445346907620353327534528,101211345346,1881881656486534708601947722181,3773396000990839745443933393350,302259054529800367040696775,2535609513438380752900200042953,34536232493505190302155,297430878405763610013012428,2535609513438380695724521132495,37783526084398935413201,2436495720376259463441191571922,36749283289814641971670,309522645611292299977789912,308303240906033336071000537,37634654943360616010203,2535609513438380711117683921372,309522645683349892941976029,309521760131528172617109983,19554471362786811105982609728344544,295011697718145550341771745,696981374102783336584288512231770889916899,37192671561568915329509,302266581756288516842918374,37192960000856571285993,37488324078818037895662,309522645611314291016176111,37193104116044647141876,25962752060549764298607202233389558,24339961177118580614636569025352183,244588337076039802588686110225809773050,696982703330798953933988280747377105998335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 78083742041461611922502920804328745346963129257821839146951096974773435970842556151967748462194521919842523823378562768267328496981823841201413490827199048055397056326432839723682276902205512504173785387112874678303799482592793365956203476945625145503238263796047576541913112633425001870811211694542596205674017338223006140687723709059576585579113943750703023810401979380750997141711968421124827815403517429112481308593035288810265565651142621976248710769841654333024362665805265020232311484007828424213874126614164044200451303607866610859118881181348621241157379756158878958719192255697306335834785392361795351558020601829493168842542462044553764669822256699212460825094827277097164012588818052156058761585420024633749143570669893751006118130410471488649865928495698917140332525256957929790191591018067425364683846128832064293665044123209014089492036753689840070079992300294830576270065942205636810730563647602217667215448139935023029896616334705148188106784076689255636422572722353854470013385043053217391222965467961619839235619686445776513211986774849493717722920287565254174777836888702486287927920702176686405617256698881201811504745875949389239528852677430825532863243962466889262288790622120121635488138747703809906195683875984246323082252419230801970090354885972911881040164902864993156502145462981281386202810979056000938029465549506241149628459652699725214820252891043346592307429191169308326130279799804334934316678646281427814446037614321685303045669601330106720800557045776070359818266094251610831583295253043938678696109343767958073653175110396846769950043493529803874508785148805513998833989647720726822985204228259361402882783758889047989871017910677733480778463459986092401445125623278837681082454194792951165426228108471271704751152550425464880934812186934310596216707138337904979623142496476946465677710143988071682855976375598511660682804652008670807697279806029523074431577053833386803178524993786676163680124070128120782873809325713404574891219214716109309696076074936964731800684802738771535367566086295544531184138218719290253859423150556893807907049729303717138007550002418598173352733718367020929297290267800359417149099209226804949645683554944562025266789389618685883970185671663365822419540758817215583320243407508528989292933426390032665628138304291159391971603410092310348069812968054872407228376441014693594773254516209211024835318629007040839674054655514481720609926515188301015824869039148227107833276685214867441370600320275561748053775973915976553160906617566304870455264804949473265984139273779825471337943076894702010332830361503812185167670463940469177627235883052382323966584023761193393961291397654421313058468744445175576848543796086896602164936995896344048208503377787374101275428033713146663958049773466212031991890954447875250314935732540858325625887022023884793481238759651691196976995808426789901663254110561265106537741153943948929644447949054015429769668294684641770918970911650466341482730711299004841654782266088707997607240514654439288558893487671828546901203626624538761970213026830238978789304287321386678152104807200436001872679412569489058862686697977532876604843408538787521087643672212418199812837494590442977023983112448068375816309231397171672079770921300999858563959291320613894881608923600986399817578069406483285414664916639881776711532157369080037670423834470159500043009392090914816393178091068526911901624906342977057330327525020900014264588928020396600237212532949967935087246578822287826906504543491991024751672841814090444182640912024391882363279289077909801545159651969280603655664764410401862976468610567371464602183566280270515053285858338087624248584260599444266302352422332903317464472726739590146403742986788198146139619438300580520594966454309964614047841213939778543667864308677500522011423496734731818636134040588133114388425635755815363167432115407534110625428239984112461471883060535809728043050645542564478765607145504247293168433074138636305460393649681370363128292026471827534724662697534610051687400597063919898988789548114655572181093301003286188957372837207428607398209019202587766580480169702621016133513081476772163189073708549548999154526897378463568269909745125579981965675541940058222491054310925290219308376345532687708299785022371486681254727988960596631026162667902807435600981652613331341295948784467970)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30830530399284500837764638853992960,308312391481982579375968772,301058836456188620449812998,3773395991840173693417729036812,696981374102783336584288512231768742433293,70456386216624323759461067773664432657,111946928660,86177124885,2535602259293131199580342620694,115170382366,2436495720376259463445487063583,297423351269384840449135137,461828554846790351815905827,3783298311641415349487571767847,30992789678531565876414272769593896,30992789678531565930457468298039849,30830520495764186554687255288386091,3773371812585659403319759999542,301058541254246842370396729,297423793991242607867564605,101210690110,479958604479581744309408320,70457359891139638563532955323616924227,110873776709,115168023111,3733781910583005487027845075530,696982703574227489305465605738508566008395,308312981777792938081489484,114097164877,115168154190,253228318989209752806616308309103350361,696981374102783355927101626065835537732186,2535602259293131190784249074267,1257898213499594034883698889313,195868859424670205243167330,3723877189608053071699988222563,27585315141253940271372237661835877,3723878398533908688737902826089,30830530399284500837738250574926442,28558900489821458297999871284515435,28558900523671824005096054492926572,3763492480676610742045980365421,102283252334,3773352469772257303688145932911,2436495720376259463445486867056,3367345621852282965716307153521,25962752021863695313052498836361842,301050571432061101766021747,102821302900,696982703330828645146361929322973008728696,4288379048182891887775764714196,3763492480381408725488492253909,25962752089563983969367094224261867,213351479155282403686396023352931914483,25962752021863695313034906650448628,25962752096817538850999688806535946,25962752096817538850997489246409483,111947453265,3179160593728676871368181158739,3763492480381408776077034001286,374776154674522877107835784,36749337333016075899787,257527470516024240295744397,3179141250915274771736566305678,2476177510334501825987165655951,114094019472,113020539793,86176994194,110873252755,2535602258997712979467032630164,2268127411667032521142139196309,2416716485041508486718147040150,11419108682474139853278416001037264040194118551,2773151323824055724554484061080,116241765273,36749283289818937463708,23041728506159402222755220095013789,67797605706496000835523644320311874466,3451278015931227928228014525119135557260448062404031647339944359138213,34831632655246777521063,111949288360,1267801733813660860311990473658,285340734711801393967174588,696981374102783355927101626065837685216190,83086648750900355681845256572353123264,287123632921345234632269049637967238083,2436545287220325404174139560900,30830530401702795198825277953577925,489630011036498777707058119,84415795448678549124482310457865507785,3723878399124258614864468775884,32470161148251430589390,2228553225847625515833628431312,696973397761173752458366480077895551161299,30992789678531565876407676504609748,84415795448678549124518348053125010390,454574999821002989960434648,37192743583977506771933,26043881735241000870702729293337572,85080896283817780883480220993607144421,30992789678531565930450872033055718,696981374102783361978372380764608531010536,5709682307680071592390374242083761383137514473,85080734054267234404707669726008054770,26043881735240558347007742719267827,2436495720376259463439580763124,23909826915584906826742,302267467254038449236808696,295011108088938300936131577,29856974733472189105270564448539642,33649779844097590301692,35420667275173707650046,299837512875153245937079295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 77978287997438726940587668543492497795819876809068781169747107823250795078034905969402236008268574796193890888475950291923319650532769257323514091909013108061164636287855230533586691490109507452905170914869887059898951103021278126104719871705332353571175126769636306767196910858978564337061244310937013472677984197008478882876165251015269782673759174423473276570747858995276693385959375143614355256107295590013283032444756682778634875082302152417272147210240195643994236946603807323521865876380802818117562267007245840009708122460035409624205541630810505845323487565747982360285590979502760426946584630372367493973215301977368143761418283814308060108523511520760929684041167637273542348935447614151333992573847966427615309709591001541855709037083504997913499943756486220198948657271276506234495344848064303035889695879210283451244817379652137202342542219796539759586949394223985862432613854284665642616656542849736497722868201060703089248855868883035244509434925439090839924809396860278666835725053311580576108234430635464988376801941084835230648247449504570838990439211930197288931448580992047740762004267128391448570685141504649353842866660004140705044053733228808757489772449882251505460005757248511300222898127937091903415714756104776866394216962081215950110406821336606563123142886468720315678188344954853968076862441723753427051223978255799071856716592143493421515906232262003183943404554275794017662401405055274414949478314974971376798196103373381585846408057698954176070819133482454869099079448327456420017801486719447170598184293343345721648610216221993289567625482242438758573430863296789835208054830359382158769068520712137921954980235537103536875561459781025809341084869458830749271241274607227514590329932290931139436282985791016083169484231096275451249670716831598041723148342950410833299380692615779122906816871591590174051733316415021026839387674474658202234775622287437563200182216716884040364413540036554600283644124516415717816663440763996780531546044893672001303529065367204935156587197426920602921382894822513675392539373991129251272253599624677886632271729229906787169336599613045746275963197564254457397599560928859723892389016693631480140442279129209646357415912053626464896780559230669900934012774250491393015769007202853079624068759651809105540031556374124119642244571974644152193949545088333370428477347346433874108961562356207210472374249675513502540345393246402765948818913381812464714940909352727248764977299519599018704084336104545286960941243789769931287118093955132738059796145613968411894486917535527131126851964547111913470511397967687461920562397632594790188990448367938232173523959796381505871497713878696308022897660486613513535185052561176444606992003482480516347300140731580996207624148157471845366280900179079326170833208317641338579997348655026357699201068042978031411952003521925396323882677775716947456293670630376788017462764366573790619255329944582514777601733276986277527701801055219470084367084955591093093734612367704468213113666510388196276278017319178694882231828328580862284742289063813966938681289619731073209498173079014021043499289972382087458852707227265928089853520136748088469795700465708977100178121940395194330153824612565015599462603745280489579820395956239321942207375865628569203515348293451508829296252909145405821792946294)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [36601258895891119215616,20284846164662158320711406885868547,23909718829193849738248,696982703574168056086794574960264980993036,34684040540910610682894,33059484033738884518928,3773371812585659403318149387281,4540129834176254995,23909772878986988360724,32321614270791040504854,85080896432399606458278514808098427929,83086648750900355681845256565642007579,24339961183164980600127593654916124,696970071039894946381681397786508253991965,3793203041324257852086071235614,3773396000990839745448228361247,696982703574187872805471228394173193688096,25962752079892577412450068075025441,2436488466673677744489534002210,37191554706249824998436,34240472037204135482406,3773395996563116707419159270439,3763492480676610709047746139176,4129922732305083270417886909482,32026394321216353145900,25962752021863695313034906650317869,37486702611429177889839,470287197922664710911759409,459410703171527897864082483,25962752021863695313052498836493366,10304702164986902995967419068748856,2139417916241583265555371267133,5709671416650001142840272022768066078206071870,51428123567027524661428130208900243007535403398362499294073919,28558900523671824005096054224491584,51428246196610387731380196731892721688093868984821355014689858,51428246193615405322450655776266165626254897149152284346586179,51427902914614251363346383506532083956997766551588915219698756,6277847121326288364841575912069991267073571200215368504389,6277790239317188036767273695105380741159375436406812742727,51427510547859457323566446981342033591582935195627779932460104,51427927416582145507375472199569943980579227247340334936396873,51428123576011376341149342067989419220154730445947974437475402,51428246148714055359060887657609861574526233240407032862774347,51427657649470620337279899074230880642472547903330151522276429,421299188604413393664281113020215644034491368500640861785179460687,6277847119135150946105148065921540803912779088806768710736,51427927416576663761187329692735683365935068998648644420670547,51428123567027525731874791432730122270376302178826234083841109,3763492480381408751883483223127,30108185147923100734553,32173968282603196322906,33945143970446965806171,34535439789602838221916,31583672463447323907165,30108185147923906335839,36750039967126250624096,285340291935891636538872930,360275538129070279925765219,442483380261475680100226148,319167042423477278177629285,319167042423459685991584870,423142632894712303955416167,423138205676134613663028328,253902021312832249476519020,406215605402765844656952429,406213243949297436000261230,151133585431458815287268463,308303240906033340366492784,279289906697023172663088241,297423793973223807016080499,1257898213499540007081870234740,1257898213499503969488221246581,3763491271455481050856539722870,3783298311641415378067088446583,2476177509596668168808595821688,30911660032861337989466484223644793,35049271596843900279592537636476026,10385831787687244639828752843969665,493256788495342665231176834,4278468280955347790035913348227,4090301392622498481251604567173,115168220294,113023030407,105504937096,475112864947218479671547018,475123491568991181428036748,106579530893,484794898125908214825686159,109800363152,6277802213400281094816470782880347474511389668737389859985,6277802213400281094816470782880347473330798048019978556562,6277802213400281094816470782880347471264762711764508775571,6277802213400281094816470782880355937139700923731289216148,6277802213400281094816470782880347461229373636698253399189,6277802213400281094816470782880347472445354332481920078998,6277802213400281094816470782880347472740502237661272904855,6277802213400281094816470782880365608546257840764686865560,6277802213400281094816470782880347461229373636698253268121,6277802213400281094816470782880347463295769271921982477466,51427902899642627430889863688861133149027655113541473031591070,51428099059071858264663733557280608388604338903769829943973023,51428197138786473681550668491490346008392680798884008400164000,51427755732175102728736528653355806507570526707452810166539425,30255578934535570724002,34682797512225863111843,766316834726783485672107941002731080239506784105960614,766316834726783485670809846966549634930914211541193897,766316834726783485672107921181183341838046835623498924,37783417951811477476526,32470161148247404025008,421299389398127102664160576533504745080086332746025267117199103156,1198451700629332496592531133624,2416677798529620899475105158331,295012731564541987458782396,35420883269812655396031,28272842538332621028572680992685456307378890145848173877978436548630058176,272040779628483008852366529,51426652242590190097415443064528325053759818359738170237424837,24795342688717003560139,166173459780896683451945461498086233292,291385954105665107338073293,6277790239317188036767273695105394042590018154300615595217,295012731618624756815860946,2416750342639167902335458448595,35569448322215824233685,51427216206937001041901120611332450801231576881264069027206360,308303093296032159240262876,3819512132756706528,2416735833167861145145346495713,2416739461273719756116578145510,34240472021809630516457,51427927428554767098796190493739515270942491289808003480327403,6277802208284356330910660290534449549754834277199046939884,26043881732822558899625518589285613,20447046011897116604632826269275375,308312981777792936201655536,17201147286443001141712603029738737,28272707685935104088784859138085539083144108893402790728951988785533949170,25680461966938727683316,183777976401605026627982581,249913038346299138246847887147439756536,167502525477800362327216208234809529595,3451258266059571739237884382780374539360910615979302851242083472020733,302267467019816075650635007,2416739461273719753907621893378,27156778182317086840068,1881891329073773311748234581254,162184639830051325739460439622682809607,3451258262443250010837995500303587056942283539824747890588915969463560,1742346751646820315132026670295464941622537,308312391481982578569745674,2436525944407211570107343934731,34978161647371867460876,2416739461273719729718365951245,295012731564508993519981838,2436488466673677744489534297361,696981374102476294813105850433238800831764,51428123567030448913555414826811514772327480926052437996770582,231611678321573300906772512327449681623815126401587725517978479776465368814875,696981374102783355927101626065837685740828,218840368692951995351569697,257527913490109977001727267,299834856075427733699990821,304684285551311819914482982,3763492480676610673863373526311,443691420259010822885676328,2416720116099134432646621959466,2387020430027524740010880537899,10304702164988673919436088834692398,2416730997464582686614689027375,309520579431788082558932274,279289906678997778231399732,51427510547860553449794445158530686355207472407892521881867573,36601637270827585770807,163513705180270131314024230653755331896,32173968282603196486969,34535493832798366831930,36306615475246240863548,122302606976214152304122268360259015998,84415876746691321939933853713387918656,37783526057994817869121,2535591377779136125314677609794,2287986436843855914930518725955,51427731245174811514398703118391621976747775303019605527532870,2436553755900015493231129433415,421295371660634727674462449262853605043764215972951037435582518600,421295371660634732424833397874350122883322834524562457652997559625,5397395639021407137048467986849182812005930315,295011108088942715088803148,85080896432399607344587011642351162702,51427853725082001251666206324813760682019554839763231982916948,2436495720228595432264582239573,5397357526731373475494443725714463767805498711,295012731672674566862411096,2535592584787124932802786137435,2228535091959916952035344520540,2337507670653596706381431477598,2297893588806168727225953850721,421298786673733907066214731853308578752968362442632489493616039295,3451231934370332871541321020747661490732471684149946416723957923091840,51426652242590190097350106856237600325511609063106811406488963,36455018197933184128389,256315592694814884812985734,766338027080376830021856888086671604585543200270095752,34831632655242214118794,2436495720228595419067758450061,4129898543899848922490707776910,297428959638095568348845461,696982703574217583366856150860193460917654,2357267556533577324573147829676,25962752021863400093072131648689581,309522645611320887280113070,20447154954256206821151155791467953,2535592586705766480249178592690,914746799889189085788320324952080806712755,691536856150918650112532729344156182189493,23041728512206245164304390127392183,25962752060549764262578405214033337,27156489905753658496444,3451284597949432654198258942464044834511735018667090504386465640650176,290166990302589734903616961,2535592586705766480255890494914,231612340929677324150737570375217404182309236031258944238627483220522593850820,168822178809387606603971444087015478726,309522645467177111901935047,85080734004727865674330674356862457288,28272734691964135431825053281647600643975674996445392843613123294962554313,33208084954392925541835,3763492480381156550297638573516,37192905966481298560462,51427510505948704862421472697432878671560401385759804694107599,28272653800597365491253590576261240334477579375895678193071856620621698514,34535439789602837730771,285340734711810198651147732,2268172147088005049414071227864,259947093583189105867265498,2436561009897618968197820126684,276876482852898333780481501,461828554846816746537981407,275668145689535280325760480,30992789678531565876414268742538721,304684728399065841694840291,28272680742443482511360118779571753466904203696349880936145647620452160998,421299188310165257198366735854744796346482991057001063226593416681,301058541308287839143499243,309522350427382521721099756,1361292982525234388692270779564035243087343,307098446706524521676903922,307090477604956506113709556,229723062631075845329589749,3451282953449383318996870349466928705343401422177991009892555379611128,3892234614885201898028365321722,421299188604440318908856440929665199317791189683290038884021212669,4143813095423579646,273244834714925284021343743]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 77968510388360269642957281024324213395874052979844420592187205181461659401475716740334041622593028103342980892634078052854563486042049351040833754257808336191081766862038619934756500518773840623069698010496974943115455391313797947950194227176269738981197693907209942897305003148924848387466287223427963649866133662985245765044600379173388770888851684826420989220444733954784756711568402756929184921636766152347997662219888917252095789668395002388116494494803736907843500868213716229811292432364361278503264065640443516132643167929624685780442982345758389761306578423664303024167088853079200228271260327414400446089343309640747831526233555655966123775178053790249303669449197079917522078267598070868150043701513504082615942369018138222027285444207287193027042250168802658083708453457779551585430965374216072786298706140586840972236367286729600511350786096985406147052659678235078015802382785856989858375358255199283699072684420377103414713913051708062739941667795580052482223458350685284365325953725873809605113245665070796422737716745507440424625962327817447860761877378822773599270490051692039354110463401113675440347528798472077514091137281837837670384443812173603151734146860754415834618551049253163822997538828496276479138637422202249210276797167940338721226873277188154906617507266546840974092630539138436615702040392898380046465918222590760182822265665783719902049935932744883238896442504895861603135709069627887707734767490033418046476010620514316748889523206420137162223406165610016852296426273159099582857724685521331848692810237219390853921497842507209797664181848851673082299395820637817643921801039455738994937030332628244002157613358991507796797777181088364038847014420291714373799855209002007393728986994813598757709385986384298863321858927635593032264404208920013034232783520389533841682967263630697728139634769207957242539377588676981441593100904898888659050230645799820072151720072498313311980198803105935350891014773364601145772162087606597830594212918028071491995437177603027745912265207215862136440861292238867695427877816559978289343913735563477207674709351898229855142702724791649394097484275725836022555585019558638596236600468550897319443043408895102096670388437629598559002487029371284954977581954180101069789046100112640158401649394048610019407793679356535465096874678445573772279547944225677411233828525601477750299843709940411159126523695286402084497165642370122073720444776370709031162289639757334428359488859927645988440355530988514087742096282545598579856951390506726418566612766922982650630231435243190359853502837065653711150435122559951500627122384500921273024633939540455178455448345752934863984357249371023919805515851901805333183116477077966014975442666182360260125543621704375156580217042160591219243097036521635074439927638726444713234930567920532421044565020627628707630627502073095857994236520281168433159576271549514386657342460059275153229010071620965277809192908917522187451213170324589173683867914925704012374891538617032684214413489924643453872523703835432701800883229283332414193079703055204600590245062630305563280406198784759875253624875806487994182287099238697646834563075247430275834642786301927102578274342190806063851952592660507481687909781208478444406113185614401549808367859546344532959063362370648661529528437196860763977838263593261901111585746850734025298713077688384692385472342909340930024083936239823946821677991937058223803472019275204530766399860548303239393409539234755755586126773858842504579149822535180154518712532792395173477690761391099715066166355507634430055714176737992041922347239935676462081121624020257164951551850787877241219051424020538732972149535210749660933171245607991806968350037038749417764495979400009188464877392886632364672071194444171945698434948700243742309349888106636174650818389374192051336540463866398509027341519121247193815385362134294875392513853096154052943427848594474930907310228879611777965008498815047133900346089167059022476898106900371995588993649001078759622748)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51427510547859457189761975790158294742368625559737610896578048,3423140386208716294,304682365954746121257391624,309521759915285021760067082,3763488853161210035830299432460,10304672454430092956116870290118157,51427657673417324664946743388998256626528845180392606238938638,51428123599958080668816186382756795204211027723010429154137616,309521759573011450078991889,222466703393909317098968595,74445774203715787254945616538280203797,6277856102254028169201596518698420592903168646916128806423,493260478438632557954405913,35273309543754053522973,84416120135610186781242953051734480414,3763492480676610709049088316959,3763492480381408725489834432032,10304702164983951444838244588394017,3723877189608053051911195858467,3451282953449383286085315067631640902825825047550913112204756841829925,309521760167585557207356966,421299188677952214384767047104042158405156974198139823628298917417,299849025120701881922098730,295009779797257610433041964,33059303711606328694318,2386991415807583766335438624304,2297859734160186512994514540081,28272882986472109188831141920369074043182881868734076169352386752554112563,301058836456188616423282228,3451269787403884335240650467173206293154767902958729676267231780967993,270830820106540948193809979,3763491271455481086042254513727,37634781048553328580160,170161873994446090742926733858180765252,696941492232277942986023552320022304396870,81345353287,696981374102783336583550101968689448752712,4080405121582948001592711845449,51426652242590190097350104862314387878040364478320639243884107,3763492480381156539303864473164,2060145022143431281212756727373,308303093296051953671116366,2387032521352242679496432883280,2535609513438380717724418381394,297423351251352848142472787,1043084776031887910062263430293261478981546973173776610060923744100098165877913833436917700186,28272990839433863224068500608872681919091020877061379374642139573523486303,309521760131583148199024226,2535609513438380717715827431013,20771713134087214659384079620970089,11151712112846314364934975364545932863846323820,37635789863667294770800,36306507388855183971954,51428123614927877768827532968841237667447326250701957383493237,23041728506159402168703226862933623,2436557382677474330519436203640,24339961183164980600127596876306041,297423794045288006176937594,2476149696628070683185024571004,51428123608921469006293702163401884663651974007174198106953349,2228552017806835285576793921159,25962742176372263129407868882032265,388084079850313365321619083,3451282953449383271106384697407901881645185573121692160199434844411534,20203657036208627144682502389765776,2535607094700991528149591103121,231612340970130409393297305335449203199580707229966167835504968271905952798355,2476144861367676229619079419540,2003805897119490486601946643012169627080343,272040631477986096472168091,14273783760234443714961346295782053087946741409,212694653870081251430629978591428777634,37488107906035924113061,2476106174708268757174098663078,25680714304861597832872,51428123576005894594961199561155158605510572197256283921749674,2436525943521749829172438275755,3451282951440342809098515393280663010319345781460122089665268236064431,302267762492004611255801520,35049241881443712377145271124760241,281713809660803582755346099,2228552016921805903403476588213,28272909954657347732485342800206559049346809603593056973172117163345876669,28272653800597365491250596689175913411048723386634007997933889945942791871,295010370201167567222085312,421292960370761106777960636519604692924833108470903824293508847298,257528356446190115056555715,37488323902894565234373,3723878398533872664338930374343,2436545286334863663240038782664,34978125583382422361801,28272842526813486525545668954834329036986884088843465201923687558484498127,281709381649664939238495953,307094462660377884780402386,307104349142302925967627987,14318461450623045387531465710610708599342536404,2525695103493445145635467237077,3169263123504034417097611056855,2535602259293131190783443769048,308312833285020260097529561,256314707251099346485909210,33060384707474399074012,30831481242412103922122629107848925,13630789516704225927292148277974751,470294576908542163070752481,3644650234838800546445638768355,19797899940475415060339222150616808,51427902914614249534674385532661166429911457468255360422680298,1897347484209788098373668171827180530537624935139501171799262816804313872772896499,2268149173217337386396398393076,243021246520722781740603126,308312391481989175639512838,23041728536384761268359998252160775,4090301392622498481252409874184,2476177510334736138526879455079,1822468997523502718130885728106,3451287890364691627163623722010600000488322269261050357122303750215615,10142324010852117916111627854059460,23123185018779166221138430469642188,3451287890364691627163623722010600000488322269269167068629924028782546,3723878398533818590357076350941,231612009659331000809262330107583161991170752756605487834926563838670203033599]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 864080608536311134529246723431671801087143510801961876700153333653535826041703953773005108183320420210347455919495879406095668531109519564923551547324593222866411884672063238280185632004229185475811423619191095453186390803093757371952970774617933467209472330705286033243980365032397480870366214816127236054538274183760234512610958748588747189693462895705752474048356064231500373136019295393668840959133107168490807676752802943498001403018823848979945963749596252170981196185820309243148141261213996927610717186799398730364061803807860426938291692975036392635104671885254479205687686313071022515110303980091391739360147566698772894862701021731670907623450563150563413982994043699263913833956773916989587078486937244555969613852073444853481649084006936821843955012046557823264518937715187810979882489981092920373096918199175123259500623328712382816616389221575744823720185079953801044315729388471746411091110138322635944661744462431103305694290666272365018310825733126658308168002059666232002336524709853510905185026123463778742722190620252545190263872106237639047367861226090182217751664861666307493615379124140537203597487449630603936463974878471459496007182328123499965484102134814602475279081944863600601345015758392990565785464455881034472923002388710597712217305547295275191655678037212451808551844715402305205189487539090436527078258051494046307700197217395706932481378890117094722663484836824725001829024158834946547245130464322591777699622912081047848682134430821164141414531628811056835797123911231562039657668597917527119835987762264452324359315188328395770699538372051779735970119206770977437095432447283266058479480870260348633011492160001954711773011953956538147755529239585375483261595593804167160347026239214199614284483044201615329104080294968892071658797027211824524906040883588895323669130826389530392095735652389355405867107477645514075397458113043429760382326386778089539187079826702420472271018247605073773068916703971586219873121932260434536416765299541553009684299745776433658182664906279945151369402214027943899329396383297293624031161810604011510077505771625855517394811800770030820972932037061283520642960946034471456579028500963935575837272006250422508317233229984146022783978874812077157888965961827945770703920064550295667588327326791931624659899742251783305574472145176288962956058316776259046342753396817002772260285255594306224194659072538363741772679196848644204517601279027472533981526198014654274206096016393937932946514048881134704063662430726843997990706324980005098826599946641564741288924065216017534643359264417564289684487087963068077351322217230727996991985973645248354597631938956165597212782542475267717644406829535045669148593020486951648929159076168678935461435323722212062672300155190684545302505088314536793239416141202861911217972527602019945067982610495531514399097271070507927612928692440437854929466300098745440124622099578646686906290553181856459796665379001753491876976859289853301847140683888932846408619044925948675312971841531352176848064320356041035102320225694108887501959824680569959535521651558486737138301472652291151444190035151609352269273865613031083938327320316378818955483032482611448695379029120571079403166220968692374464478456054621151431983910502420443421604893443014642139144798735135164902461275356147156858196258)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451287890364691627163623722010600000488322269261050267050311202805901,273244834714931881091111054,299847400960540079474612368,20284826335851861729320266833139857,37634654943364911503506,36602663981589582616724,1633553424954927371564205739463043518437527,362693684952237913229596825,37192960029470452226203,32174977212080062175388,30698553024673011177630,51428123573016758371210170367699072201397594351304987888228512,6277820180004615179691119711814771795811042451188458887447,421300393709887824648292839715634599092746506700600973541430434078,309522350157142350796527929,766340949593024205765659617844407494736220693103286633,33945143977044304173426,51428270743478168508402613045642360517794069185533580655106485,766340952269124521283694363326836690001358991339198913,231612340835301053158642117754717415945513318517165493790339832746531800127993,290175255597014609049983482,1393966070950869225589088713885982123923967]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12138592971718605953066242937160288700801270948587250301178936036189065565684956825859469575513069720670089007294985327051375059816606251429697363997058021921904674616546725813974867228327640560345042042961385911172663817220310363314014482976434032850016095284394518283908272905006954842766402999869683678180635599196771749075646426806710101665012901622100583996878126293670281188358830383374171308405414709477780170121392854225722290199656355124355249541468527427566610902728755239080653572053594032325658821771758033845956206905782386211089724286686697141874079946470312632558510827379986329859877874269538133670667719673848533636948826721397184799233613363551054133337254120945737788159106908892939698678948291711290815855936384328524523582404681124993681437001618974077537744916674074474195447597647740939679616800487724557239756175576399641310913716937052227186938636779848085980054235954514868520626529359908535978550412171804657374725689153093498167838072793723730731655338321123820235419020621100185732334286339040953465424552575838642822048103961844560122105464104317432528609432599368662633632901695772681213190428650501671569241122693206669817847992292484049807767600018745562090430445683075168842091477000951737765217417791467427613045033683014909536048110131736857242240266168873976060794172827258942971802025640796649084908077175543653781243099412399985191773662763333314675735620884889434494519021996842654876690291394087009461689337800599051934912521263104220479759796357623701294972364495748969933781418923169346881015171715369754648382134887410590914171692999908096124662090142159217418525400828251457928002967613398722196771048328683710617635992432486805649123136256944970493752802791573317001731478289069606141559569916944517616419701422725309626435405547129934648671934352774943391452401597261484265107867410996237117501794600636226195223358131333278824448302573063463406661540620875110869202131180618494672215671203178335768828547548513226818819823577145984632155508429958811559233552671374144005531177127305539601238901288242795332670473916876337661787595033862281752542526506803385963179203146184213253631089998701608410413435275031010292266142361773218731717340535061356543095960784888713395814608641014734700508785664880628639165793281033287562210188424240205519087158067492617586592603561316354571121946614145472151726561962661940493884872523010680667150169532017952323378011103834262369206581804869407995700334026759912773412853275966296471572497282939035374292797590891849776680210487559316712944749504380523552718637946871905910654718282423374353170782406825225960929719339716498250126096299867815582263422584919367687192802987955422732168876081140390561174188415533605021436932072376346580569974812521065655368370633456590659023146014205989258476286630214643080979107351327269569182346713156070277491389608804761692993489206)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [766340951867711107710224296254876126328554322253486608,4017553956854799004,766340949593024205765659617844400410952309208012200638,37488324131594596031170,766339488760420122513020076903788591310223851486354116,4594082886394813125,3927605124642085574,6277799224630012572495164852546544497797407519395789314760,35421856179289668885193,6277667510081810314617932722430683380287587300805874457292,37783417916627104864973,37783417958408547637966,51428270719530735213987610191449197739308769544488613252602576,51426652242590190097350104861584171614707332927847542232619729,421298585929104971707521168221555656295095403224966897548150086354,276876482798848542256011987,295004614078322860752018132,51428074545133533577418790509436943708346653916483137372592853,297430878387744801109088982,291385954105702490733386457,309522645611327484350405339,459410555597559907776633564,308312390563164690628418269,259946208121428378947197664,279289021235282238562310881,291384329711228145885453028,264782796915679820830972645,6277847120231990797949678234514833574238621200320761338598,2535609513437822187798076267239,2971186667866548685143282326248,421289344784687440475992339989143398781894439958157518955525085931,3783298311641415384663353432812,2812711000024906160493820418797,29856964834787577992600495460948718,10304553583165017636569135665093359,10304702164990592434862950156376816,10142324032618538864017868066003697,10304702164991478743359784409111283,20608176124192823071773857920719604,3451254973442807923750014499459442561877954552777083832175612788644597,9087618921352024811390322480585462,421297580317638351740467535432609101866301943662227426748404767481,19960169089388443691848181800868602,84415876746671973370733302711711668987,85080896432395979681468193672747457276,85080734143368688331677951454622817021,28272990836142251483244323186719072705634817494996679695976423488278665983,6277862065910701039943108163187485203569510439808836475740,3179183572322485750752964516701,691534197289090749127813928426111381805919,696982703574217560389443564147258583030626,276871612173769171545463651,691534197289090745501036469582223857687396,3451282950033879701513437234633712424613586481085941271682242858359656,421294366466075749820603408618687311624956120376820477013334432685,691534862065506381993547226121776928299952,37488324114002409986997,461847149182795861154798519,696982703574088819461061451322748981091256,2416730997464690779602815687609,51427633159473885881631675893253140115675489008418944682204090,51427534966009501146783667787739558633655137718848741144533947,421290148229183653544978487090592427838673928598551764647526964156,10304702164991035156725125017770941,51427534966009501146783667787739558633655137718848741144533951,34536502762275232357312,35420883443539787684805,6277862084179560731339590447866295437077782026086331096008,1822466577016127052733388954569,6277799219878883398546918293629116015059098362965817990090,3451230285852717668512898331008996904596507018838133479137154142477260,308311653576219420471172046,2535609513438380704520614157263,285340734711847580704873424,36602663981590121454546,3763488851832612035582506212308,309522645611292308568742869,3763492480381246611295070231510,2436525943521749829174854392791,2387025266911683102404143881176,276871169560024181851691993,37634727007558166059994,25962752096817538851017276697385947,33059411971728812841952,37488252021223999970277,22433835080338885352423,421287135171298837278027309585946078271299779176801995853772266473,307103760629918017554521067,37486918810581583502318,23319422911065019685872,163512407106055497606972960848680131569,290175847388020042164214771,308312981777786339131890676,291385954105731089848114167,309522645665377289028508664,2535609513290770771524779252729,421299188653489155682624645464661747754962685773858043344972585980,309521760077484977357626365,1897362868810341959358519846051547568628180789201374545829103587460058640290847743]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 9754156550037249822297524845000558254979721975537666957683076933543216009237601283712541665837361073607950374034746018317770506250880233600855140552263564556553427322401454931525483899606508237446568933857155507710701953753103498316821646030449149080079480388913311582193487761486068397597220131761670187016945083444350619687001328409797802741972949703153679331666365842804437457171705205313061846508883429297804864440611490264372054353329880848754654200623831053377869961699892283737966454986658202016572413198062657007922660256497164669613811588819515647431922500148003432229768341893858682486732898611050641832619347061507445464313228684243285553706389062437499310152754327728857257652105680655761750502439236065773277714364659971177255610563545546878153416547442961404612227582488884785516647405069810314972217958642820569284566558027720630372053956576415135164265080482499704430588086208832262998177381072653799872719134717960607493228450095623581399353020327502361748087155704570526166308830267121430057398058959903209324320082909119916166942405584898323880287267928632985632802982805859135414674530837469159435704058107688979692900762373869739993740974300503286162204619052687523308514702394326253517778681389208905481002963273172501189064100188930542736397194429197755473419394049525167303932130241650752350073841748236697421828326416335323038755258168351349815773444480785886325870086126433405453583506372118125078636811205899728475375536790236632633466314931063579869300497151916463631051915744366796582518227554798719732510884408521802371097891992004212751826428231760045143810830231646576242546165785872467053262061954791452297073102214937478304762572818962919958149598120959042526942834953305979163978669526528498199924286004487439911647241791160951089363446365815890298238873038389546819756281276463348724048857915345003005149821516571152481060342638604758186256807017249371986242946673015616856680403990191298143277876997086373654838021699774009962532147965843127379110992254073039036808324923367933016491201754598455482525719379422780423961103460698071562152043512761543135536307050387488450814302763120073224534887543433689676377832037857363554347002854770871720917430090165709361565313852551746951019203527757269872337797504165338203888442364605370705087780796056874757079203162248007571347922283453387053890574615724625435125380979262865760749808569085556426871258200319703836497772018571803635424601481207452611601368946508364288744543202227355115627251408919570499990099851473673572627725901790762284203037577424652862118957938976374362297283194141082552677671898788755007390471034116437539847698031314931181402420148947164033801699638032279484645853390536905803440170933024309560943182959005034496953868315430679391357340173111872077421043432556706737520800566142232289572380034967172108973483986727761359984000240224937793619487488182783495663624702883488484317185983639226467521391439455863859739397472459281734317992044661889673591612708238833750082059155077613407733389263084796697363926676375942876624384735258357766431113336132051766760279359835521912100113686491230689806373816903838947766679893593719672361631117094411301034978563409156441084871457352331921722720566136055640644676098237173743486461)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [85080734143406172115689785660422921224,85080896432393562271902303833058974731,252572792570510914065176166085881142284,6277847114383664960233725017053654785293159254942089649283,2436547711122496689609221282954,213351478877943934578174558548930469009,2832676409492867695369397935264,1339504275514120314093336072836346551311522,309521760077504764539870372,3763488853161210035821708483753,4169535603750789950874880580778,1388507594806697312102865046860434286288051,6277847119133545281559159501086881105775455064395835415750,2535602259293131190792571591882,51427927284867962814331407525389805496962393896049566129495243,421300393734365836704348367727362514162048365295998504290696993999,51428123599955156550493372956029391038024122969603136520363218,421299188236557580751152006180873098707703518837509278905658154266,276871169560024183193869633,162184639830051325739460424228714716482,766340952269124521283775512802519055236224829361134966,51428123576006990765801579829846046847623731874870543992659349,28558900518836120726630940724338071,3451279661435736203589342094307983720293892101651647652092468546936216,253902021709162212166835609,299838398426794626219515291,275668145617477685215927708,45749042318667342388639,3783299521305122741461758975393,191031531319292801675959714,270822702007711306288635299,28272411101838795239332252357841060425606409100887985289024241189943123366,1339503611224640976504080513083081382501800,51428172615864298474245047296950915657517607674522453867929003,2436495720228649482054496198060,28272101059160310374195366185194293279152379499562868422287915792088571309,78947109091732979096313501723914189369832446658383217795669422,79549710858330100449641737511868886225136669367420482149588399,80554047135991969371855463819582112851713046238534727671651760,78947109091732979096313501727240950249190843244751934836350385,82160985180250959647397425908596514574876852645948803466272178,78947109091732979096313501728782571853527581167771729995406771,28272101059160310374195367646874336574301998679949818630559736460629646772,3451184211323280074975020732429635782809696683478616410948717872324021,28272101059160310374195367647409619799928377426803450032491789944117992886,1531978380427328552252959602866572497797040652963350615528062299559971208474694439191707852218,295009779797226828402892220,84415795379334564111387180996718665149,231605051876641262585408514627130402412480505550409439001979727380154522213823,56377825827973983313344,3451258259430192126021728013875522562291701463611314310977605023047105,308303093241988962637880770,28558900526089675608296524681813444,297423351251339651318586824,2466273990020326920764349259209,2416724952245188803124070227403,1822468994720084232015351913933,4040782583748739252703300099535,309522645683327902709423568,84415876746691316183847136778507492819,309522645737393088470425044,2129479336930903436314551295446,365111831775401148487540184,22433835009961551109596,6277667510081810314626572947821914762197549706378778418654,51427657673417325735393404612828135889369743960856341028707807,2416677798529620899475105619426,2337507670653596743769121791459,3451184211323304600899122533203272013303640720147444773766949044657639,31436566948994058132970,309521760167576760308506091,696981374102545643634264981916586035650028,3179184781838457049551477841389,252580904543996712395385896879654739441,696981372966780199252088483218218273381875,297428959638095574791593460,37635645818847963880949,3451261558474659117600002481580131217444523691044110582943497633832438,231611346929903930973967170532878584687598759661050929806484775272002247106039,33059303885337755950586,3763492480381408787072150281723,3451184211323280074979407199883429212449464131587003570342803016687102,5709671416650406949516481134643069220587445759]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 4423931706684021676205842514278731832281434726291551780154902841237791792030782408956717831112985658962299396902028597897843175460222019568934461079747254483844667330958327873300062262366207458927144362966604066918690956034728807380939256910727206963600823524410929373795023298275971823418462026127107262932920883664084382613124396959835450487052205869377350786801426403071868237584038605816620740886698193079204698821063025369945750748613218412119565050985202172943505308775067887945274851375051192508716909267754650743753791674378515780926411439322122493783887161596251486158697658290498511212394298491528980895206098238779898174100329891299399564159388245663804550985516109564690535999881003112598589646348767585765102532497972862364059199797410497339431994491196984778050460744422190387217739691105071610139946508435006293566592044381329620388160923639561198850829104993335515019432802412601730240884978943156424471425034769063242323746513718348635143079465268510772349281220019484707529397332685192285527705724438306614836758354739673819296665651388927703479040003044673732852621557279472256652034248915470620541484583971321609242129528571304331853006483506161185487091273183787169000575701888927498159308429244189111906640572175398984982940667567691501661553050106059450714089713535951588048268213769714747213399445958403878879349727455919988373977374975116376810146133118886966285114564542087882191554560155934491921232946739378773045313607815714804590894172511592727654546349094593661742825460747314306140220392261934293119546604168972903250576043669962212815884878781977611669816407417033412793855263967097393612962986470692780163121640380712823977017097198956068179079565270634980169888673131444060008114602017726481577654539010194688701006198752531282245074088603494395176396251326318712756790166666417980269594604524121020691201090556735468506077079849807033842342897966955857003241487153622455935934462975702810954193489343555433732275690690520218447951509335560258902051507706943332996664334555334405023721512066973601118612092466417380975389774852609294406141262280354748177041964537575041602095420517923500262739894418634558311173375999356734788055425023080765788410561564180628174394181990627780015829732296027075117682469487174955239244450515077548603231223223806001697581565966599763646585449882183618284427751302459616452294373465812234699181975143769990455165879456753393137935377676968605768792453917713490526860379380437005607696093303311387658812798024002064907334983879258293192822150242850843493437549771564793669547685896583071827807692291631691504620384781068112785271757537704595780153278920175851035449585122928497813863571200525644404136312809875602796994931584343202776541997138252686754753461052552290893469918826645012695679825299770915809350751792494457303250621437127772697149843586496700700085779809553831905678065789792786723040088586464792894862776356186974917739384133839733299533774243988757627737808561564528483051251345591088551239554185713315810744023279992760342587930753763582322534229978469471046283778744643122698425708676783486275506275627145014681666726779095023520989982975699932228379265)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [11062411080211254139453978545289241812091936259,43403303839772958888249568872088767398096995467885552550374664296404524552,28272114542425456582294513215514843146716029100716119136263734412071312909,304685907621590061551492623,473913090099949039000690192,28272734687026617031190076440733305131182507205348989418433260051795713556,3451261559077628686128856100536807795156328461288932675000261986393624,421299188408244971813783617343830933876873264337150772294630415899,307103759260823717947416093,5709682307680071622097304717422663407875563049,28558900523671824005078462306885166,10304672454430092307594128318242351,31436548934595548847665,299844891680750355571580467,2456268906358843221427883908661,28272990837787754838975283094073433688203633587976434159964028388026261062,4107749086650342991,51426652242590190097366442403691709925911607737801917539982928,36306507388855989280341,252573441607734288093055238079165406814,15173064852528383440886769256275557,3451269787403884314288562013153701628079434676229362339790975147089510,252573928583635181723568270829062889063,28272802098412620572371115204151562808295805675862520098309430004562173547,696982703574217560394166525173456816283260,257528799204034895367741059,15542751928102463267632467990844170626565626595295109967839659248377385524395260452487,257528356446190115055902344,257528208872217734170648201,3451291179565755701654501375676548638565649167756388371686383577636492,302259054529800367040470671,297423793973223808626892433,10304702164988673883398495185706643,297422760919513692418055829,696982703330828660862397584313145031958170,127326223795015379088445182720522518939178391373409422575897283690824767026285930506788507,1897308584973445223099666576393284185814535468677820334695428204596585021316177575,2525653999425228377071870549672,20446778552776890976761374972976810,37783526016212301487788,93547211594870677673669864147749440223517839629997,421298786796354517039134661076659797604962260757403249036772679342,2535609512109836822241314643633,20609027887392046307192482953076403,35126762546024131370677,31731696813386354171574,309522645665370691153436343,33208012896797813874360,34831578539479455080121,309522645052762382226628282,259946208121448173377920699,259946060457416992473521852,295004613916182279050862269,285340291827831633759870654,6277856098234229633293963214975543082036749408562907619007,1257880076069948437562737532608,1257898213499882300444222693057,421295773125342764129595829445788793941470131502452946670009097922,3451251682232826025805556405078318892056128538030400149273334327975619,10304672454427731124352693495111364,10304702158946406058651975116922565,10142413171556249846133802480869062,35049241881443711800614141754646216,85080896432375420562882314982115385033,51427534966009501146783667787739558643338350552271916914089674,680645826567266807663659115866879775743691,766338759660052605725726082265813085172096687152209612,51426652242590190097426336752892397946055248650662728096980686,51427535001928096315063457969454187550789240781440925094026960,3451287890364691558320319667940226883151636401584408634813998426791634,421299188604440332062460396222803974353327995029259159933811597014,309522645665370678268042969,28272802022711375313530249769420384673865985282426370122688269785815228125,2268149173217337386396398952160,231610794156568321623123551288491933481089173064492067049047232442831817580258,5885330690495101673832028812465831274374752977627412078319,229801432132036503306617717195569444336800544678097610990127759026671548538623,4468072241212071681,2476177510334555939558418128642,33060384707480843722499,28558900523671824005096063351299844,309522645665335493895429893,37488252056408374025991,37488252021224001937162,28272977346294484346103863779653555009109770868962334364074878974817115915,110348280337824833009084591246181799307020939501326,3179097725453571856390997417743,85080734004733911041550745019358289682,4129922732009629100674005245715,10385831787687245000189298854502166,696982702600533162113296851814684260572952,28272950374823258246589925099508449680632560043135256309044112011190771481,164844231250270890557362369942523748124,6277811192866340855884000226319977817389130606814230912797,1001911596980225380468667250389038479318826,2535573241235889101223127457579,34978125583383227965228,20447016290455841378974566117941038,295005056854223827994550064,252573441568004149662038090118461300532,231609579934513364560845342317834112720911256282396956664721604040043055193910,167502200929530090801243688399400017719,276875449258699078823485240,259947093583189105867464505,11062323957292796487140220056061835170238340929,251482546468226288100482883,1383072381612636508013986206405012581326663,127330170189542410324820643414636028995812163797246420394397296736549319968760222343667529,299839283870510164278189899,276870726603950640061488973,222469359995307095705198414,309521760131525973862293328,30911660040108546434440618560200530,253228319048607898755269169909230116693,1897365582687527836873146558078792592860739148189324604673982504742772100920418137,170161630605529641096060999639754645339,2069085621009077348776968584234575009324893,1546383987087503090764601872170458572005216,12668042985680237158318705482598766630346039139,15543233656668264685729225013486814606249176276727702970318815155267403188950583385960,51427829205153347397444461956301386563708130215980950247874524,51427829205153347397444467938070786221634321177326686103838687,28272842526811075677099611881643013538357841310078194864441860688920354784,231612009551486273006991881229417826331540309849383676180461364963716610564080,1742346751646820322385581551928058449928177,2416730997464690779615702163442,15543189207881984124060807045135488868884339984053152659842083415776854353563895111679]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 17525394981803954048493305574460753267920474906611700708883747004075233293685640024663856936553796878356548110524748485836937205267324224155493119249375587067354021547357306002668428532822501596294770396031927812401221511962857443373995282730964291506757029936083653195499026198343454032736329467649407377048593994255057217644580755003594247186146604522397503396710591345814293634384293345725600352657280506295169813139333503454474669387284686524001743820920503123896263627236311477032540056926319566755501577243872844837408272948513106869296029374620377711857647584241530121199958984331825455959601503883122041908364650563220501458049050443528981795993030682101229258640191563376474838620640129440033340331655758120300610550251610584914376345281104176556354409622845440946070499771448229051328444078750748192175677434490104053233387648586639099364976619030633848752153749343435976907793769283168810099485187076602979230895271817896684068230036272056005155996779935259792058838172297779410835345609897780967389204401709250192581629937321473367908749580592816187558305389490246245274366886077577315495814801117548015249772493789689810450732364834474840209041002769949864856612544625592072225015806710297287642779504337622979330209449510735218413728937533310410159717261541002972871460905609672198267873395920591674991981834738288897021213503332898350050746513106408478208210598520076085373648934179372725054177724205117023595520348308684340482549829755400998428452031310789551529975734692460039215583827489439561446719350921950724273632585048943285117458578443539952418578330521922334224029772062200235702968043471763061253075736764264344140768451444812570588231018546847371773461389769865989674497465364141541493332798752244202563599555514075854346792975553130287597186211983412458730300339572560218072592729254858638623431291036784024835688994015439105074262684221804321482687045279200209730141566820433984758597221777089156923485701873249065509437567076654272461882054930781660543284100518461510915471573985419024273084654644932161912489833406061339668130670200177973233097656630218611973210923329709829694396808229421386862317281395439375667197832306207573453807368189671026608139344040172696875562696195450557131572040428199248676053079674657592923923589858683948045569333144241869856523484023386611381884057205358839032829927338920938711167572415137027281479325515463398825668753130702277863268014328761556254045364533168923541727764367997543466867009118021530402328557216727227046654290403630646814326430529693598051517918800625802608410825832427226481678314332986119515509091123186573521828799986735248857242468732639832563310019438264245123273406159305767826303595712449011566738745943928796586316540954502488203466292290549323592158093233638644304578814655562629324131252518121407781455355800111172021794856941164951325105303814979114620771703717921754219669758501059698766822038164687613357157813931440312728560079986782564590072826747568491039603154112951230648629313030027817515860082776363022099027309279884467003439931131560728450922047277810581470380976398175368419199462091058289179644583268607220438406880054958940388559135823334974939821598537298584870225504547170745177470032331261587164551857911200299286241278382278250677483124007630999073650951476772237700057627636625308131866327295409740139839058435243293794634660)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51427829205153347397444461956301109192602600432228912402964664,298640689669089370341253305,3451274722511117636364698716020875676069062513560611756199257813459130,1897367389730012779019680787779152173614406847479612127335025764023590796896673982,151546921076557315087465407751392010431,51428123584990841285862257976541862035844905036445247064678592,122303661740750168514241605513676726465,307098446130153936842039490,252573928226992393530623672071119347908,127329563061018667482725191788600512352794788756488429176781279986726135206453286936682696,275656339322847180016230601,299844891194440768168042698,37488107697127641096395,273244834823031467629715763,299847252377682207286141237,1852179558909848570153367347534,51426652242590190097333771308539715497611359355845333897617743,85080734054267234994841383487504130384,28272802062203484689239194781139645055242397322756059843151755468738568529,1852180768130816098759598711124,13426431681889259134246946808126044473337717085,93547211589424830250400676521039218308153017803108,299849023751484439162298732,257528356446190116398080365,6253318212111586411106860441511531905814205267357126271380,299847252864026974766277017,2535592586410618522291388588442,231610242556103946169672818067642079047474682202991527243915821297260796223970,421294165574294301020667358327383050748491752988883740761607021047,15543218856994730653012302321567382350521392801080017670109080702153559622403392184828,20121943068332158246753002627834366,1897365583129239581666540810738205853335114614969169338774833490048172410604003839]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1139565149662913611114894150360267336079062504152756357065390820136872126532465683725179371453749758095613816223677291397505410222517117909857789626791679078262909473594408393230013433296572892547643786773857990913517492452928445340295192252418824959052484565863655411121645224485879815923644096136698821836252046117909023889480398647151156171312372110008766744738450546824397064697770558246683457022329769605528007564676425497223457957446842707927373629978285074870182178936887764531722955871606624345501187486913206945700303046636387684804506280046213044091737347970371638395283200880595942675248131123627263606440090483907021805056146172996330594018766352413185121093040256749322585541344516192603044220153889504237153338545948847136071875909630582094004231663916312225407368089903895473499478573941019303255187303930215216769468460358542578337964140121494920327500218098187441040550149766232407905582445608588138313211274141329351564650178880367570922580306033288205026487318626502262524913109763820588121033206719294255867102231483985009788062168137258379594424108990917593683493938825031841320734196875544214774888747336356119052996164953083512964734827288424249308223025992937177058570649843138151460838915089737922245510206551745098181801597368112950640545807027703621583732063096027358112571337260310320304185376897773122910107163988700043891828780265721903742074314590899918050999351941120492377507682945531200546070595458470558351566910230567611886321666920983850924380249652480793091704942584171620557109008116520265885674758982094265875922138724975295431277959076116325618436567388262566123906029188495440985812320084583133232077604900253026246908946442072941684119120084567062970786644934537747951622349912767124073211543342896233747673050801524468439265452972940214753606256888953680693633926249477437160562909558244695950749698108432240318510846669756352229104669643118077413248784469223382070452328055087411436817894498633373153678714116818682044696782123591100645809867147159364646619868695596960428853049570553405118892373834019005009749143925991272655175465165101569354903077525188792184382993842939013147268347330823054844056422578183547653192867369484204842158719524149004156728130337089991122110122439171471966511171569651356424090716263432423708466518463087242998565897531831553865141193167688849153748843898219078238167529344226289805207327838841053303888184977707111102699774384787636096432112618672527368903324551065796419156718319912836050154389877950082057312137422297773800712512979954385881917753239819115894247487031533947291252400678080034738063537145789861531785244583239375453880173396911485069435696384279396897542560102605329696500073613348416573846502076753827028653617662483200813698879486498968643713590442041855744115666228393755801047657640466063095163422477702057298885506364226067120606381983906425863880042287970414519286519832)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1897361963853401409743092369563669823529884623150189246170736773340717319961092638,28272842460985469674094891132418542271319983568668508216441860406641599022,19797929666752245684287226529293056,2416739461273719729719708132097,295005499576081594338943746,19797929612346304102956218670293765,3783299521305122776650426032910,309522645683363088960824083,473909547334149812540023572,766316834726783485670890976509446410268944402949776165,309522350517465499452089126,328834907061401578908132136,1897367389730012779019680787779152173614401400967412620811748900583986564153910057,304676020473101509591966507,421295371660550914574467995409089846759434173118984936346908271407,51426652242590190097350104861584201322840536322622404883391280,37634672962157171811122,2387028896198043255503705383732,222469359995293901565764405,2069085620035521687802869211678606472684342,307093872112330767941444408,252573441607618231214372233678394139449,5709671416650001251754816520731342321277641530,2416750341605069359301768160059,421300393857013385806912022665106745714660184235706799014322021181,304670559425987830271615806,15542751928102463267637410731793428490845790989724651353248636800127576464041266029376,4314012766935694327418956614536601551644158511494241569000307190309698,290168910637725959495099204,2387020428994507089476137132869,19797929608717460338546900405560137,2387025266911773189790659453770,252573928345834637301749856926650245963,299847254161309967449891661,304682957223349409549296463,14929646208587667054961133485564752,84416119897888222538150001747999335251,51428246232509981103431884241958513954689086346734014231913301,1132576038193868484915195230697409452712792,301049243176385011509764954,1897367392379946371916198876513337646549871656303765164065219858309301332278682468,297423793973223811311674214,276877220794718876200477543,297423793991242609478181736,2525699947904433569438148830057,23319422840687685444463,31731822944967077962609,51428270698572435244215869692147649223237921716939563505460083,51428270563869116773435671154087130216374841762733694162740087,85080734143383199721626390246577939321,186110094013833078342154258689424597886,276871612317917347922944897,1350402616338675437877422097699664854393741,309522645521136743473456014,696981374021465533701562055925855207334807,421299790960959750699188257424085514771473109236803207540773921689,19797969280834093634738913020617627,93547479198367212617878394292471603922557884867529,51427755732175102728736528653355925354661955232876449229611979,11240904201946077245576854656297719891614704589,1350399957476322504020524118605972898751441,2357267558304716979222925648851,51427927428554767098796190493739515280613897846725036877980628,421300393734401769183693010066704790183399406525031101180490458069,15543241087266723386195865684725239249032572424062423367635756104503243976783292179421,28272990826267014378793948228586601227870075176970357970204488042265093109,70000534736149136061084422610247206070816851953741405097822117141863557918656879194887444896655778815]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2165544986390893831896015204416911469647241457388591891456380296998763919819023386462742839937405280307732579596752687370254844595508347256634649584830883214900145800478860982397827944959411329534378880349869759910882736184783048528519326628100486198485711373562658964071058719023967049828879510397972827826692061752010492894091665778370053082408514678933149164935117643769601789732051835004627835806834153522860239239450180690105998753239642766159270299061066612960034703442018950311205004344275375383603139132882965012340655313198471858788019528501282826638225421909559843102651540257977224186916959198753333322388627419671751014254617075180646001166012747253726260745446545500408845111994593507361037618423298854672479363882016564913423133312856902642893335257594519441709182023212257788670616022857917181801301271346563519794954274352666959084260885055120649213479985448061101145810328631266640014149587642239957767490934395834807714234119665954494789406564547866242753539478190579609786054894127624924904463111513227165271974448639156837222955339465957965326156976841399988672794319962924906153351502392542477608950218221143918645101375405703166183818085986614845562500256185773679903597928685208890830452840725421823152862747858151906572100308074713042452433074349544646647617811187836351823284287864287694477390164177079815604194551416150964900202524701763037448002030575216221643468259634065322960460668047543441228956984154050891102013530809666695679280938356852336100918794665509239174266781203102617305470388380001467029950484504335483427183622070437134334816465516411874575692427337121347668155133567749600795357422657011269013674600862097761196251597809968429451726850061354011614730385150966109638524663354764418659248514841849155977014424259386826817809168253134797392442737397452751119056314163716043043410604963060432111149600653816032392416698732879006522378590269129952946462486426566046258365497914615118994752793775134586553813553126934600255039781583682085291991316047275875310942793681808814628963182810899749546111345088264609645051346838480598997709584096970775693389224262084081991445016806332428933644088302854527423804132145680396495694399903723038839654827758772329294587043882283885375083795209844180768216716326415260449445379123892787009142727801816069892318458216109853201500073017617435205133201245970977205275062550174971287513973934474199108422475726321052164664448034447417818494942605373784306717485519394027026278913843875655158196624559450775108753339587373293677692823031965699178963868506936575550930070614185802396265862575021074158449785304191505947212798494449660826491456220454621299553108857772027077331595351095995222660678140389757142115765048297250468583378254673555999354503066405019522439230381963191721539760168478207438396286428977567805444619359986258731317422672725018465843428570708293129476423315916785537083246481774884959922973976554645063208424846876462100442661108772256263515013199627829183636646985145568471146681829088512526508417113253523058085608140304293839515294025541124832611806761977785642123380)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [20447125209835894902472200525096072,1361292981389320393919099802024787689317517,31140950614475461436579,766340951912530380151586327854723815571501804216558863,309522645521136743473456400,270825063190952745406735633,299846662568260596524950803,50624630018985622590722577452439230203780093735039232115647774,252571494337839955330280902384207963423,3451278014324093682621002249610880127956116571110137173439695895307558,3451184211323280074975021312249012938772559164169203302537659809703209,12489680591534613516787882594708682994537506096,51427486021943030146151852371018026402313399312565895053616433,6277865059431518927725870957373899338469404622380260566325,2535592584787088871020418606390,279289906697023172663289144,28272734696900649103824589273332796142195207577307344545971615890882340163,3723878399419406447471489754436,1225128189454999478375732623963810470044999,309522645665370679878853960,37783526022810445784394,83086648750900355681845256570205644109,51428123614920933316761818838435123725038861090879885760439630,93547211589424830250400676521039218308153017804111,37783417923224175551825,10304662507381364878620179015968084,84415795537810231953065727845861958997,15542751928102463267632468593813784049825381285987575266090290253880464162402550883686,2387020430027794986775653557611,257527913670269359289574764,1897368297227240908938071752978759148539363222499648071406922923068225866886456692,10304702164988673973479284363142517,226096285172231957805475190,231605051876641262585482161220444777226738715488695414321142842268801955702145,85080734143383199721572292067951682946,11330085328228370215993663021981919360278373766,421297379450382819001218415026983807109450850231736315788827338191,421298987638949427110356678442392486722244149786193840973894559231]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 72617854262505552421332759715711836456666229913291905323268850297002356929970048401141407876053476233235555787483238636169346222533690161486204135061534528191639389617516266785211509340618989583988578337884151889581911626163100145430837693843972524771740660402891150999297368053186637951173152467680160900916574628798422217443043790987334833688529919007099716284492419007083886645039208785821137818480199629688159137947397235291295907836361434129429810535374497038021057852248347985725384650357158108981956122944342987248464015515474905097630827932796539013764083046230371292601675277049229510481963985820891410097820502239943498252456601034358660431584638621130003886132891657999136494245294460504815061644845938651424687231300119694667780522721988055486407826915126890309982447275187018494258307622000126098419800056964966185560554786716953495388903322401595826826084144453837315246758760354388882535695723135043392104775604519546235868858966437349439078199444016512009786450158271721640858689563138411251622460973200154963414254059590928503822342122203548852119810729596432595254689425493670377921923305286928314642384690428523119110201202271645885222813082437012098910650563577403128050650416066141540863017090384123322052003916953114504868388390298602552025315752397850119916881123511501671397477405798015965561050145373423312664612021564652820561854008772455175640821192560284928614701901519961314916637075538308155813631487351983119823161359687992106044992874761017825414134424239345200820306187638364602492497860822394337728635573018349092166829594432748171380895520236101424634290230242835288510269400227770120018426787837011706667175824093852733576456256465018675120014528371500092037464090573092507087923554684527544023300256177533369300701609041522510818737854327968791259055507766203047197235287341327212372929436582043822530542970387960346866780525631397009921194488240189924146129724928529317248881226494617436259281624100155975958513972708234895448494627840851738189855534882616985535110576901398510736572537132086194630178207199058413103620327584469283930609913410182177635358080975102771084911807196538700569004583722420597018325481770342715809521222756578301733170944498813306872926094651932569420515225902002839040024055454438866231410764873650947807473198786427642195015487740350069580946913851251830378640966023824823771543477117728473397146969928932183419756794384743793380987896703322886740469505592760557585695492246117188215851947929407509689135782117770454798583176767614345427921949116622792358073574205129253213664675445578927434145033968220955162974182201485229124438700474976111404427712205114860375926617290857460226755032646802414625750256535227320470964352965266319788038503267580806061391914724182564256089147094216952065678425670153466560731030509366705252800334577969761205675609718902749751807132553022227784678982833584181779093493143268597057665247627880101809991564696410177828787053710560029190016705498288)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2525623776427347999349089085127,6277820161735755488294637427136018382111566769448089986823,2773064276442190584229998601994,85080895838114635156693484116245718801,6277667510081810314617932722361338183544407158543442224914,276871021986040802896422677,6277865059066054293632283588747500447522455342117699168023,25962682755250377431154673724073866,51428270563869116773435667163562803244916066976782320557860769,231605051876641262585408517626133323458206675205809769893494919741469117818786,2693836112304666820140830271395,51426652242590190097333771305942972853497573104329510611036124,3451269785193363625460140058374623756593977987874695534237348084492260,3451184211323280074975022561166975280341601434109306839834765813852157,680645826567306389103476360521133138159615]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 35897863054471796342137551015896581325809918934661133521127174846571773659289770907037634061866341327009516422139732963163285270509878782407957861211192445654910203140014793733721137266946588399889763489828771391515939289331531083478094200362065463265031978933377328013342187233232843793615979258043951580135139583919313962123455486241524310813219474129347043985838875851459556589200654652917875690499516063482621170641139851133949302427627086940474469611032624010501105155838908647188568351423579410046045553019752826901065737330064540775061018742282551963528624972414742031533159620429551349336441925112277966654174024504028688108027050692413522855377921124855981496736370183425760912617530928013575309838836713301495399888476060651770614592378522160484869168604290829048635037298504312215432953664524976628667586858994918390166227120991084680155475662718639945754207583648641953394538868740986148031269298606203761952479796354999973422096803782470939874783239888011735633456059826976736674278937676562613643409122046336332227876497246220177948345251759121930953227793073551513156146375525026373046099936279289320321190658681843563852348743687096597899177379874608418649010634633004622239971009586954659647793095131350806212412641318648725108374345280676449257797587220243072112781927196096878667361007986377782809068673238832912859298935338366391599433433570898782123475618347390799853621313430715589475987483380046256142927178411533299512640436058593087622442401373577492349336546244448604933337768416009218183942946969565613081714643966795739546145117691157809699417303917289788564794934112120194772667040387938175639686247806462012646532380696275375464687952831925284014388667849888384729022482003708297359601624927390107768595877087350319615557421189506408376579020791125184330946989012910234960707504210434259091839625075514771182770995861999318989074338077063577339214816352287792728515156657277673421719836966621451051251222746847672918194728800931647443717702563459117229721063616886945948849386228046167713569832806883045937241931892019669024452080797432609169140067310116069268971719079244340935259816315599463009694786144616487743011807524485992850138225739509726705897316308086756437894498324332142837404294133663312570194325462921139461555721431729456908192779734692443256985683091657779181087282100810920608003285502084835113659518251195204120302986548954739344870248864258090642542025876715968813553156611553165495429642106314972835574458946978062278281261206591884061854730724114688755759776550189688500579923513240606942188302480960622850382421558667808031272950613375753370860123163202701711077985745999222452664576709233615360649428526256204545081490395376886887007870667693485645053026738308065529115592336218497798887136402427505222522481556332900566214537525685546187548879711683605755924779648111731584794421521510283527568415808022)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [257528208872237526721669200,2080058390325826637983610346104371633105055,459410260233473144847771843,93544535489109312215655113080827170862840292813008,30107896884559181424931,37192960029470448068900,275659882268902548737272101,34535439787401395218726,28272101059160310374195366185194293279152379568893556136901096055395985703,645089213122155358714845236964341733426260326119687526310327789864,666480772367331037262859836337587289991035892372924064533859707177,78947109091732979096313501723914258700520161271563481103083818,82160985180250959647397425908596583905564567259129066773686571,421299791304283645893997036378247070213648478438430338596276709676,28272101059160310374195367647409619799928377426803450032617901731754191149,421299791304283637490273396965358428169832483971801340375735249198,5500250407233901816949348302011502994693067345084771146288932770982191,151546921036939606610116493107076180272,34978161645170424457521,34977837320018503051570,11240904201946077245576854656297662713785919795,231612340970122181266854462033539935124433986310203070570750388481204612409652,1393966071031721560597864620920497033881909,93544535489109312215655130007707232963102168230272,355559865055420079212540468200151182525205935143068449156589494544326932212098,1383069723238527350535207828031382486985092,41966069079656149166153458213489812522435474744021941629323031482274326987,4314012766937141009197306311031924737944062080176820009102499306711510,51428246043940462963826329482058156406942696374305682610891223,35340392586737207930216092586283839927689408294335618411565799136834791910,421295371366311770728217334604286974127941749775487692071897049575,377270881787523836708675855134042522763162658340881126700116982240523299236351]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4207514116798957550534758266397392682690192418866075865385059328868218773635926956419008617828895193721934248492631152541105480196453673376233403744411411429381733821271502134959920847476342827938732661475376180133368368142228742903580159444668045579304441550724532423092145216893911989555151674797776164570885856263066674149562173346245486494017688728490720677416665215459720059302700491935726664905649377997195939999552920001937092269817557970243556498129737559198912575177883091486882136122953813058770851050822690215634059012924115687526005059817179092813872082805297237125715940336901789795437535251380035236084983234623739223653968430478504391539208494482487799479310343436275409806014714535258213504927083649978081385754585376435519090467338198476360749387212942719228053006529433320984541028806770325046246885365969167055193385386211553987178067016496307849015024530660343059106363748062872667042132111683778089415792570337314886759038776855741065471393355014814577678899184215921754006331015055422930574191844497781960861754369308228270199800578187627923039030547756157374792999451883210953952224240345106922442535138414720521717787557154396053760419540026461367832128952365168254783292573044139839840655116212313249692146130219703405543378284374264927018212931529817676134226334916374521337082495645398718552249955711171909983512953022136854354873317050050606893805692400818189869490792993486732832538791072279474560642984200299632328661111780358995142772997540319925167533136113646641283921788736496796842644483449860509817894957777906442141889922562218805953603190263425433461968547063131954493478261925253592737360374539960010617085196836955212353922868385358939611168827959871469432934862122881946733070942565285107087608499040128192919599932722243882575825402416621794440860501065871183483540512302854768866715449266228467823848437107409051448098096972697607504087686677963630999991635960479022761096690414659396154674425216163991456146553343435519898736226487433079018073581607472470715115168448002028537708974054758583485713153036124930237620018395553346254878244303986076756170426679525882161107876937168342767824210194827287292591532148960492962602401654004911122821375143125681482391535427562981328913801489021177474888535013846011776119582878105150079411087170292343172554967658804138669441645521075208868152126130115534000356384318601694106641318676147205885999000949503481059488884791154471222476974277049346743223903226003095332155659834520411407124655966813333590468475133499647059441069294095496899372657999419310668589376756490428110746230948682938557935062812555188543949673603455256727064735064881025069955977612034013052375862844620091322200094151720482669930397859115828019270238858941521849665937137182527607365797929286154188299741893363930298938521738414983684678497575535634330079318031509039219351698833625827331003800831728283288039972203841629375021265707815451301972945931490269700162589)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277862065910701039943107108472548997510069777299762227784,2466273990020272877568820816457,19797454239743702809986264134232651,25962752094399687247816815367072332,3451184211323280074975020732396966016966996125408212975088647139142223,3451184211323280074975020286278596265550757131216281798864774459697744,78746241836200605311870756465373746748880705546223690827344465,79549710858330100449641737511868886222717194180525556736371282,80554047135991969371855463819582112849293571051639802258434643,78947109091732979096313501727240950246771368057857009423133268,78947109091732979096313501728782571853525662472200883578776149,3451184211323280074975020464771682104483424698230477925146184509205078,187009079642007879913691357771798400609990314082440260684577897606414157090032378100755032,43403303839772958888249568872088767398096995467869835776705795980675426905,1897308584973445223099666502788595047188186840245985083684174789246544345452948059,671417286039294655389324743897888549156868570479347766577551288924,1897308584973445223100269864720877501323949095424317764632239122376487275976370781,1897308584973445223099666576393284185769629081956441081018482636470077186668145247,2525685431496448285460685859425,51428270743472322501853288769193169766929331362601664930294370,6277856079599994532564754145892198357730342533477360904806,34535439787402737396327,127330048876489977780254899127660995216757659809283127355462900277182714288550304111569536,210377886208024209373014657,766340949593024205765659647587602350931030793308252865,28272802021065468948135199131895982529247735152535653054346988669922880244,152215023827184312238058231641702214417,231612009659332648724790691029118663766463251971608607024162067433525758307091,92816594896481717500214769836454189684361878481690,6277862065910701045388956235474020254906804781395513092891,126291994953408136719734472779670137667,1043088755042649043112167380837336498624596872430014656835711102945807210171529468152036371331,1897365583129023846146048656698843083900832095463743987483024377921602765737339821,231612009659304668116349261735651500344498080492083619509225822930483805072327,1897365583129023846146048656698843083945411805795154919861088770041121720538934239,19269194240849080712955237728371405911904660450,14419611507800576340518953647407161684767207968876513855182210213944774420751137775948609751002111]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 744197800332201916980089586765005467325844715879372489188629879246266494357884078112336073558198482373210360525763831551955000723766233357254604851100993651990641473821727129370287965481877235097989231130199425756645882774513078191288011389325255357902688255709634735294119103741485959901315003836935549549682618663192194014625662996928438256614230314528084929222891836552426083796591163047097687214850610670440603414704163554130687984535594294526300117650425944940723889619815626389150046526885919369901826545289268157999600897240289649267653594608013750357522649799706996997794689751398843345316056897589495089380587634368904553074376946605480101284876870342838022105938300603345602359966772557446893779511630077976050195421543085673008065884231672427365561503465007994688740719010664352972607900556688207393546153248468366673025416818118736531961570239161878780925143768652312210540836967081067169997907013310215357450231758477692577645433043322330886770314624084390362351153124021358463596527669112892278729003041461125594415372249924570352023490524280841934140247762812294974598912010045391161968768464096265814336283418776163130309731895177356759794059260738509156759845799265219452882506393851121016387918756895210551862438265702723368673383091675198789507470686786521478055033864228025515384271007764875440666514861811299659174575627138891289741354374577692664145869564021250950581105629063872552486688948401490192642258428515462245132271359312876156397270752915667225361253927742753509528748415969118616746545245895282166379850453066921461040685854480377834321148325254897201751193038750226953002886211400743797964275055663356026815098629772199381501829569542301918878512656636289752768528435947659309504715739484578595667772814788862203043579530888782765407758115158372601210844990444953184331231289675170466396623518716164850371665097261718565594698454392936612904051505680297662669841882374563801345717493177206968743234013377631474034656404135717467708817258905914865915609121650197903129344585316060998823155448800932073885846826573567407510339804116926828163789193289647645815759688616035429880630095608607739566522141555977539411186841160630107331355320641048145429480908469147605444156680483377194196405789228048722657220862463441737736270098887735871217506775500012209916835608506755577674968630443953957352201593856969082714608459273339667313986854211404684652593902864940553926487436147595348221855522062064324531392098974758981092593431286031982188947468483762244708705481107934209787126045100865912261780820548032237574511344318135062988168500704195002511235374771904757962684711636582385059841080896826067106662523002203704723957937182773251992668225088134435014435827628114977904141774720805938479369377811766447403242376075322604220477535692722054887973452203686578923206562973390866245581246970767426000090773731978891196501310996594852202736269427549735299461277178229448999237531992124177174295661249480)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1897308584973445223100269864720877501323949095424317744815526496939661086977600628,51428099029130804302450943273222186062143840455186212497304760,30830530399284500837718460707810490,28272842526811076093974317592333062805997225633318229383371421964340997307,231610794695829790969536862920289938745043472862946841841989263493364875963580,252573928623278292400632431446867750087,421299791304139966033317219884888064035753391371089895132685577582,127330170293281264012162246337799218247976300358193324341734596414131940610047855901453710,421299791304139966033317219884887577228184537494299457330057489873,421299791304139966033317219884888307424668635191134982499701009910,573444107619489168754193668126187571233894729851983260940351198909466794387020050767123584189136850824698,8544974932669366829108431504457545833995410179169415926656547554614127584002665842743575258770943]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 12050626390879872975048563094220732515521186099752744087906951216712811025677014021715144470943141373655948985405321530417376975431974635625099526227231644705744916224757839121510509605424268799146691818085287621587109340800007256682683022059409277801019060727185394421357156028149259431635793437757236094249052242597510076366358405199037091821521883086793118639568852445793898224175414857069233983468398819037051739201553933903313190718261721277076134677465540335924338218323695746551294135120091852059306559593648470112201283847821473180294839525147724805863849591080691621495616962976485448037377209695003123557462479481492500648803778374686543690064434866472253381859127690902947810408584402564740399219483924552799573714557447697290086237116380996685516556157983066828772069898140133489301860960829558582596416775178388322622284101305352103106826626889047455253149426996828220285871489175593422895529737249849415959244962405762556352052999699802798947882468945171133321956589213966707537939183873396568774402019016147910616573610827500013372040247049140796269087481745205742799874534512956740770880088974905878485604610318511859686010244552709934084818241082413090222537973229322404304003819194897754841668962119038202194752527858924776569583018833859195489115208894071490606711910375874048776978291433362015994555464643389121025254730233447501600063568991087730420041495480861484313824941337660194111241687860015038080403620453492795235927744751046145598643140959551794291208539788562329000694270644421902891819481167658637349849804636732040692604946879001445777968918911872104547175649966521804920085613381193110958362462525755447738589470699871914983136078924709625546750835942364848395595721841442077841636079194221239078855631017934397536233603035369890077067576606412605449594230799249310395416876806858329535165396566169400901085669071300381554848967691833406764272284607724800231434044373827023080394475604632031230464018912999251275755873715915589505750021068997586746647344579611470410676304970722943534232283242245057531820738812265611603618548797232166181865040117680997264317956890112347881600076176055501665766992339298252923156346356242106914924476101257304755595124842502827885080739410430528333436378451066295248013609238367090617381343779437274736238185151914026844351095245699082073712812832203051632145081323434064105471879381432108698933137656553908688055180274938600250124038760416133482334613060626991660964520927048697787748558611109816783310367625629854109190671313811735388742588574583466760721772804941305740995264628950915152143563788933789889663367586199983471242357000496576648000382911922664164521622026865491197323756733001234232361467441126653957225512713043308274539448439010815543471893412194054181207961543305430908933756271224307390796043412148575221321927526157671868520531297263961455703435265826724394263266496)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [287758586387105632583102129,766317930942236244044697939551487069473471212370702003,6277862065910701039943107108205080202630843650088465346228,28272411106775710743892645294792173937464267100485689061016840298258411323,70510684359373280149718200742449846583529802340497347037802300,162184314865784846490311425783475121984,84415795537810231953065727845861863233,1897308584973445223099666551858388293290727763209564452531766788870847384161005398,162184639830034396645680959728705974105,1257883702847407281449993219931,256320168604431411650899804,1257898209957242648199701639013,51428123513140497702175648515112769360770912214081636601343895,3451241809004688408810298086221057346689433338246404043139945086234555,3451269785193927589806951002887531203668044543093519325192155581820864,6973078024404856511705353418811000743777642546268641930514374568734365221159558821340190245549317298374750207]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 28357275396862575770724342515401359274551333864153114251314372682633097117810934950450100940640623484491297199661051460956921357475635738680767911120453223439937888225747905122093982256539773607720836508036607828946021253879148243163011640106063689613809752942795243912960910217355174388318225728338384538050780785084950739503635311595359471158145901004891047626652924198538515977828749357384076889693604792402566779367603867685452555956959833005873089132813277778500755065676009399791515326704747007395053653209675614804117627087544651319542610152060678331065139252712299729535370930628295825046628728066095261600168857499439091019599776924237406594644062822281013815083595358656890475033712448005624891941331505039438021420429267029629939026086183700977149351199250932508196672760521763007090509667255563502422560372872334303316575059653939934152014370444156785698831221574772781042454588047232495364269249658522125839736076107536605904039626316740967774272910236403672108613732068515726300857791490330244451653914667073550245086318550761857474776082275538891573606202438260172544146691920864240838305947580316205037398113234543402882604513457474133253328844652325892150906427915883889520166150785583821538711025752801045370235547354336470766308147689620796437439738307900756342853451788936400319528233186447136858517098387048205812576054658964550074364984578036548888506567006850622768899722447069546912194793360015643738358747302641907426214407213038147143996367976888115476478859853077874284356684048011136053247795657746568942930985952093638715304346165673053190696122823275129052572064525876711718674323134360434180354035795198790278757429958754153168109459568922074993512550383986657512690166457603676742961542189788325024823906236596427293678568411206086039163951098939054566755907022376181409727006563906427201969755981129900431943076524422169567473027625430258522963627410551947555447689753361466832368761695548577936229012341749717624324038504201554133887798140002261605946227899975726351818365511780374766581861938935368181563183814650212370134710192090262125251284651175005171363060209227006890716807522870682005220682702017345973028639193820950132142522178341428590291255580344554772522860689634164841070202597184710396981997985696481626465820640633389214709922926367358232612799753205969148935333678932530735353534068237903493609647207447731021821813804215823730555481009094751183905139160524165641519721970253895664366499244285301957716518443044570905212358861108195766358861397879176577973850553594593002176394584968467380389209771988696154994194019261198911138119636034971975584213801936645654554903884679054959002709821988854001949740286447176152033710460947343148002542230200410638481761595586718263311172742489484437567126287195001414225661227688603137026489124443159897128046707284)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421291755240793686269114096386455680038299708911040114310129823758,1383048447557819633495620414372115571847183,168831915168293740355013379687035416593,25962752021863400093065534578929684,307095053028245837526741013,51428123552051517294473607809205385410393959468639840335998999,2535592586705766480248910163992,33059411797997385592866,24339891873029890508270741239017519,19797889998264751588655474400473136,36749175161640532422706,2436561008569273250905637695540,309521760167592153471823926,6277790239317188036767273695105380743077836820072606117943,6277790239317188036767273695105380741011801483817136336952,6277790239317188036767273695105389206886739695783916777529,6277790239317188036767273695105380743668132630431311769659,37487819466751489388610,33797732176031713472579,31879811257309774590020,31436548934596890374213,302267762221753456221335622,308303683645916501410689096,280504588657459513487667273,1257893372483076767402978750538,2337507670063300966395765469259,3486192698523052831414101717068,2535602256783509215467315277901,30831778362528642248748757804822606,28272101059160310374195375321319218832396907257705421501715996535170183247,85080896313541645765783302704748048464,15542751928102463267632468392897479680678631465535793830163210903630037813117015994450,291380788206617160766238803,51428123564024138707493810364257190944990822312090860642021474,231609027309503543238793967990990878314022294024192380093609078779477417177201,51427927416576663761187329692735683365937577755842668919697550,3451269782983823814604028429542544816123068161903576961561165034336399,6277865078065664803694883164470873702047095435218352255191,213351479175094277214083173126054523190,421287737822117265059565125142804584057159801532792609604648219029,1238076662218841188254977274336,421299187329248384099138477963791214521005464689322343659312427506,421287737822117265059565125142804584057159802418236325142706696694,3451268133060186871685763016756734613201531997067457340640779425460734,1871991435241566983685945569791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 7948662076255024753813459054315883252125180982882077479382522846038128398868317982133548116590449878498669752389130973677277530340141720028229182883141630630595813628902600220659069060415509163981163080584989587172474135448248808850536668492300256360184321811877122072199059398947301621725949320370179605794408820899257246115383096067775514464466945615170815261154847820640461956265660333297056496376120759269204141566333000140667820110025071062010633483553247911838344475649759753617959696133675628707936105232264431781839183384313545124411166981103380660114631291765809534024054361693820390791547853970838776939939174778125126512541878207399553873589171146982284351903652059419333987896938444743999658371938360367636632012464275196872898817252261246300630654135768060424890925726960478287573665505900898597121696509188762728622869782753563094943611513366054998926534197847771596668477529264801810713590187636258010858417392864649079609356235945907157261775642808644550332346637793447781607740587811043801369200857693869684620502928722873858563631413790374526579129791525935539577419357317357193637917465714348561238713594217822435469328793400397417134792473324646470675192056029281501107183345257795428880256894169220473577304507573822351685953467177498819347153942099112043248994008453702790233468785809023150641482639705647861878654218267608793620907893710229775660923364028666257847063746498061524579314182876651449276848980561868227886607400781512058784267300444800966377945747047057369888928064618456314424841503191788143594458733706010736872749991676880091467077932329710901042061229043958678999132303391628419602885733694958265303530013050684545906745849692643170438190410335969933836474175979341660925965036069454476190140074542998245327938923106846946753759420290149653152574706036947006207541965360847787927695551778718031466254294508527243725123104810440447921326260299368445806318756481102063713858955598871525700262767681987120278342582619923048238090516009103482593051569531298238187625227646173404560923169149626947205547670987053955754565301421846961015539725369587527520783341805716117030046495726592947634850170127321879557333789956346921668940947756403372256185221452881353376523507577278760468801455690504095063234457156854811570178564677290943334385546697265676198067116390773832177915984786146981340671974456681865244527380342232319019750194781608399487201730843710004931600305091040967615163297835752880190777126613640469464896316836087657316668389150997715038645326628114594013458990569685466535154383797121909346744990181099788292199190812955171115393684141864803276416591277822862795015069349085810489333368515415454326800818166572535679223746004154767375054219465404601834280204730110496483566320597847559637597820991340123693154275796550511846916840872150809863593945004964713324844325037203236114377793772288398525723355842373175251311946016063687968829046465406978352589124049173506156528802498415336518504567348498611149406168917280208891893888191958164075130785921766249011386926788)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51426725808363923957466445940283762702290014745458585799406163,421295371047555692114350334337419043687278150051259315425930818134,309521760167585556402057815,309521760131561158234911322,127326223795015379088445182720120686330437173799987302962737522492168517009285504245215848,252573928385564775880719306025218257514,28272734687024809225911238991290784530488206210207151463695428552305324654,280504588423245939216593520,51427657640486404531012868995846986372887925603066903440306803,203120789515474282090869364,51427633054704313552667190315009058057628849248375478718214776,51428123617904954418597552757221075801177017300186592239858298,51426725808363923957466450593312013747355134349072198202733179,6277841117842580806901937170913355095086797918906073657981,51427755732175102862551891538899513827120183982411778515448450,2416730997464690779610332050052,212686865177129276496447943445840835207,10304702155317857712377011475853961,213351479175094277213506707967919960714,421299188530856596839076014210429210020238049428929457924143493773,5709682305021128614982271691762444252172268174,159656301639469614595145334123723303456296251303924847794604012860889346081507109917078176,297428516934256602317959842,3451269778564744192891805171802149061535804184659179192626423972934309,3451274715078416156509931636715141252350509883821658074094457295123114,3451274724920911677596247074366100930807738469927294972878943433962156,272037975092747905303884465,3451292825471924943262218817419141309075390783842307568828109716107959,421299188334685194986829225583854865958848862135233828885250355899,421299188261089483122634695429684841069600265279157446163093697213,307104349664727064778846911,3451291179967539375303599287644365577057238149626755557759025008259776,304684727138066730312479433,6277772283673937815021114047893563403985531148717934949068,421297581396596030627862057601263713899349765910128767662560293581,421297581494720652073472207887599652737550960400122369568098136783,28558900526093807769041019041919699,3451282953449015436259808860484938950284637437616642830646455621825239,85080734143383199721572292067683250907,297423793991242603572081372,421299188261113437499979773624125472722248034068249594362994799325,28272438079887017028446432507584143538988625810787090779511371766787125982,28272734691963934294847304887229869151228253856782876360393790529754542817,421295371660634732424476585951173632913058252849363168000606122722,421291956108049218642898539134375679358639308714765065181874533092,28272869425869253221076518034285327404423855582884578171058030677106537189,2693845784153945568554172953319,2832481768008691151386056274665,421295974360472057022169628704237162999127455955535681049974452971,127326223795015379088445182720522518936181948221220333303322532768956074994068911221945069,3451258266662247107533546012555475572705540215187817855829553624036078,3451223704437139199122624832675926491463134692841140341754920921117424,421295170670767576486990608430412539322030188208183931912498098942,766335468961884214879716354005725985957536802295165695,85080896432356078487890469630212092672,2515722674407389901018160083713,1897362867485152681636001963773064995989144390484156165831825525045882910663422728,43403303839772958888249568872088767398096427629725575729915220851990377228,231611125993140993674645764574822548890684183833997143564691833924690683802382,2905332102320024386270915985861800939468351361408113206118736958940875070276154127,28272869511444329268328866746499888324310815603692812076511220281736344336,51428172618852704036380391832989243309665290267538610023478034,3451291179967367622056176662449958750182996782378700404160185555137348,3451184211323280074975020286278596265550757131216281798864776339305287,421291956108049218642898539134375679319004675718699447689132553032,421300193038710893887951179158940041763552702342439739649023718280,51427731245165677039940624779345736073880611805013006925869961,3451291178359620411171412208594183230048036333758933508848884112077761,421300191665526045968060691686109053061961230300678104032771748804,421300192450172743088384783765805160407085916880358809733560185850,301056770294751575146148862,158218882375440341931127227193927804785497641858047]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 14658469527885680067673270490114299425882025040685301623373305325819080676028927064820211574756323286939128879942606375240378095756110674307314996925371562798739335477650232342895586007866958963894201985530175242275831148990523248063201108335493074889443309490395351700458502648218480850919233083549223222135019025365312020302408588512651403483743014441218295964395273899761998362871260308781592730342476775769795487515289947970206385430461252364571209306031574267918149179661938931883684122177019504753865808221701367376453931487476296655093329515273937285614772167487656035173632384776091527128350510357819774765813063036659645856004776929072893423546197249025941093365614368312604296874564361429350801604850933691872060540138681748382475662367418575531852699403892766337158827014741196693402665959596260763117367672106392952844786745836521067761685462175362584664963970455440297721461456512705416068788106180825661735870671792074031339614988011123507747495593181731101697650885884508993684638129744725759857216646716540153416892863584504289744951492887056871684017960846288129080545856627423614530241397914684305372811401774445921417629102752567615378093544872282412557573731619383031603369398783995287236548505861654983941530891681815077602259398255552599480287418922606516661348630414219743067651676452576573945939817294313100871026367382942152091797010708538519777171857871998899450514891367563562499895556501780026378204910114697744554165708749882406521160673942264726979506597399105234150256963735114934243471036038697825298354134759570683731681297532333619748802674718563519769942396147606432845871166296538827613999065169480851970605785656354429424623621480991960223934785319506043582914134790276058761965499994392985833030970226902839988222673726751552146055750361890397650927769781843263590516384221221421948689917117959229030209176125294668429915844108241940730887972221449273341129384019696937605628134998354395445716778197534597262749179309606948051822427807187937137751632163413234661715927419643840166755676050444644045342194714360640729250779335211415133815664930405085953666418507727978283513843447478724850261986829957903349431563892122809593494749134955823144978610969703509653476932555414473604932248759018837893685129188799539566501044538559651110594717210536403455112226903910020772536786903502007543119510095566200817557706320420779671664616968858415625807401054984708380650747511336943291026852419603367554875783408045442337898283623083815355681009823831517316868252661764346119401398081378512990680646971536086396912420335277692943713602483443030065211308170482624603383157903579809427699181831242831022683833956480551730947159557150577400952543327184344201318898402816732714588077809787679088788949921488378675590546693464178943044171106265699018988710918465825171827012334184475488805496717345403064810586888297355050984975800631918040287123278467109782737840213791184623906076666662447569719948766465235651185824961341551823525526445542553542836899216254361305859192925436683241531815312444845547854347390729860008346653235870372247473102247038547892600502021228239371260280980270253512973671028866840009995210946355884608175192007303033730132034)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [51428246232511077318884642616008865792279283895726265047364641,28272869486757340995148627185672328132531382178229018133193067984285774894,3451215476311701774664632296908994898431954508724112672580839880438834,473915451301185078440506419,28272101059160310374195369839840514427636923508040552903038633045025272884,84416120086082913803378940003683939383,28272802091830602171446791554767586700304937949643932711824993288780166200,37193104124863022019642,228514579497239598546564155,35049261689694742664409618054460478,51427240735845851885119450577926718666860800264916720224744516,28272734691963934172184804259324985697329464257096666118501283495410578505,2387028893689268060276178302031,10385851615280202795499763614626897,1219687656266128356013880578235401487004754,2971255582984306988123725280339,3451251679621625269658065602723212210737374517570454205139864209241173,23319278725499609592918,92082364671494876976240320940938712678578795754585,6277847101230150224255598753220491285681289550219399050361,20284846146524433545214508183237754,6277847114749040369567115522980587532214861298607389062268,3451261558474634561754580603766885739113888442782545993846344637133953,28272249347095908756361240692938325944278136567045662743971132035233133700,421297379523948592735078493253778874513452868916701162105893467311,421287737822117265059565125142805152133086473294356603194527626416,231610794641891793468979531980033145284180279532104306997364876106502027261181,421287737822117265059565103364733587825603984578930738575413523823,256941970635561630977572453887991697375528191014873665423484043118064058283389,421300392532781578341845134432702014193332598047314504842459657608,2387028893541549979299991532937,3451189148238784635367957683586712423128929594815872693469218411034046,8544983080315766553438187644775402312858495863028063033064664709006562989229147423076049031706111]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 706472368183349184401939340079798170527375284927370228293480290184324955268728432898831494733245873082037963156781269895342520182467725014389634919184175827340111801449240801955672178381629693308398765550646671370778441067995157863989534180225210029032679778297026377929401965145161161361091224727202259921433281841718241949965098335086710158870258018659553902382535965533029857009315714294554591570250211617636928772209763282989480636694613129217224549086378959874010529987026616160194619655780359305643474964901922335948157231885154958210846836377251261576491391019080796029886655688578353520992144142799221572386039731170411076364498653618534850729489548360789155101489362673126110857853644664458984684312459549745011042036331831656932374032320946291596788314332809807333392832513534499434926151806253650003514253203059069463959883376341194905311510017808709978372720820234391902195135228884697124060843658047510316276982902463938303056218408622176435859441180590857841879990043558785747603768536263211928590604068244334888720238715209114189181032781522556298395957910907546362313952617993324593610337106602659193853717880282021575254256668747247050274054536980486033821327826860841576958881597417192248429094492883749990875162405507692149536272309606094451766767584611692489146760997121525197062861172859276380503834370676803977913984102589808289756515354470602442569016818703440895211903808509823173275277409343370802704989720275025733308859153584898447501063896157935022005467004665909699520979083833429675284171463580464343295466624841223911295348305318810712543294768109640443089565256946370318527435272824219005436176737080303129823379830913841070092937127426523653698107161029583677754148524442091509451866566391227286396259480152286722207175102583129827051880439519179181655880566784782539481490976151890948378676366272510901802266539725056869891759441019379602060757240972022689289314600882786955834201760992515967877110627173801382103854349549921279846575174876935762875446686385150232290801750855578992317263860060056238113367344053721603416485116544421623756270842072450694051399278475001091059484882689483568276101730095054584007415574467069019635804754979469949247076184547953283222562841250685314408297187421113706098885993152945968422626528618431628340761361599011815127556419937194942320328791237330829892268553692349777696907067698237253682105878905080739286544504375935579607947451873038587266229836440469199454464752848573182741878198156161696658166564568399102516487429339300177020797530507585840110770388105434955672476333687666400927049512467148724045530125041683717129078215258904138534864564007559424271621082641364344080396610368360357704285158053508956027470890607008903048833371295126624233680096740117528093911257790173548131891958460710896178898416984027131535877864256346890118329285235982948413693771122088429574422531532354579183174765055930235813949395831405)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [37192905966452840248901,51427878379718357412546875013784825350373478317537320883893830,421296978770291544824319532738314218791577080666028128961580414536,421296577035780480076750647247791133500926450115279683263371589193,51428270713527615365355658682797536187230361933912248064849482,51428270713544422723409724261677084806014641248089164789757515,51428270713542961221772393358758881121181924965069508857214540,51426652242590190097431785259177287012373747623901843493402190,51427878382696532284793162240033999558467565039675569670633039,51427731161357327148837327837873633026598078325863211181454928,51427535025877723735229724285864925214439987119982945793652306,51427535025873339141092971380248535848132812145788922274690644,421296978010140831845952868411632800713112293167266715510185571925,421299791304199829140382293668416956730379092853215015579736258134,3451243449889176235167348931363316977945074690092739269013193641342551,766340949593024206430436122634343498757165768795666009,421299791304130985836328223284663605617656124212043675816164111962,3451261558474953356748233326377688924635252397235763215242386687833691,3451203957779800529216223851463961038174146631667807609487243197986397,6277865073681159891701509633355001449170910421862667171422,6277865059066054293632285131111909913966020774429841077856,3451189148238784635367958129661506091617809358083102452957267207566945,3451250031907405522985404190639187592964826041339149495695506873955938,421295973992607276700369268777978295493594109998200191406576678500,3451254968421077486603530655541290746334111519578979924914314717083238,28272680767131876659130740687201028466670618355346410560525394699105515111,3451292822257239688118464088021416324102839613615095159917236894742120,231609027646524269744507322894549514230976241471486510359814723824843152602729,421295974360472057022169628704237162870328499133793088776778462828,28272680767131876659130740687201028466671024003538483593933873644131235441,4278474325141597772667568862834,3451254969023752827953851928676152419101684244966742286265697862334075,28272869511435891936290296608447932738201024344588227588899946230375691905,28272842538333223998177120037659861266834055060485247133237148451450304132,135287463055390069129531603961314691197541354937174947402535973621975569065463521527346824,28272869486757340995148627185672328138513151478848114403865147840687683227,28272249347095908756361240692938325958901429471760061835740739048360031903,275662981718265478446724811,499305107032317927720138501,231611347037743717843363470357116310306841414673144590312534148003757856569098,51428197013063352199767066186147141804581264196221502936233742,81853547903477443977509067310401100442682784659225,766338757474383572296826019664506287527763375844931481,51426725808363923957466445940283832047483953660202676120369050,231609027727390945106849854202431826491831135754615995754563657850515989903263,6277862067006916492701481158824396268559142839503889020832,421287737822117265059565195930177697089377048449460053665985247140,28272869439033691438683147179825535853077619053988512719172588974315059109,212686865038479994162790933477553125286,2416723743319369188481472018343,51428270629720361689705121443224794849726087132775369573054412,20771713090560867566811786294933454,127330231016536296836163158258316907080152691232917120737128630905781855987700620308953087]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3169324638165945559611618484452124924573210914739817741086943279027366706810466021448445882124401293896849356494274932565105224341283429995215795251704501729886772480418091470023739329154406046282954401364714352343404545749480693248660414295331163695518786794932639308838898359323107139335919729847473021550869719379168990499611972112662905469380417563319595308304986438370083628979598828900595728673945487086367894303399068034726594426214778929830586542511949681034480721903071923974361889723223000849887913330140464814207100710168067088298571849489621880456855950795466778825733333955245527868403395918639338303112104831220400631666113220814186484275008272745178834613070687438497597619375890594167395750994407846615066791188745401186077354045304773236734749700101145694704172893172658849518614163527611349717993822253849588843747851148733490535606725753165082458908781294648724326870343636530883439107737444229007668171849254832913682194112696233381600320231794135756074304980683862117407963166615496768058375901661739888889700181791543520591364024391337614991658966506123205024118605027802676042604623324013880966177058695246638989249762465495003949687011084928548450541392519301309286678462627294711630369658491876650017612302035191001987780538541018203714115467122368492287063001075410493173606486227424031905155332358562677913387262657967510729435603243647559982075256217585725411110823582608667911961944003698808786409115598662507012950067658095233384913090110655273716761717315969711547406355346179696542038664830153940591090656867769372250413170922014594037385185752198512829385739114804422499433572342981472202511994623384918138067977969331396865291400642522813596447885823008564073446215047187096603432114123081223865987034593419221825807739690408970244353443312515398420034041321523399638282372970413766235043835908401622100448055232276679246956687485617261919279265875313710112147947417403711559434314186183293851532575235167053766638778008252904376652474617491593685718428418774508286812011430225401896900805551522866686085414433991755886416570698964913879651659190104642059767361714035962735618873924829825230219937180191218479317536857952421301157158474259382455165121324605568832441459675948348100372042181609044844951888478044941006484652734053348706548135520546006316768246228185982491927668791480957569457226457376063909818397147347139023332469926061261285764561263649790266118974780622595776205442972517384603353484073413013688908625655746046942808787148722151268578744161927177540526880992644412734777385497742743522864019796171747102309916787753866877180300982172583436227882901891889706943513031680037444594913869686081224384621266360423226687288588509676582298582674893022454246116474163083040953433132526245836693762408326851740248636724043272761675988490277415235571495239354880067469043151631391485893827074638743778854648172245276904384232043139199483302683745253335590465213224321559459052419964104501108882312637592185839098169452057164021932833582250329304596196202320596570151830756239089977046135346374960968552175214866167319370889203849819131529980)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [28272950397861929036170925987662003652701496915847053951836095309169866785,28272653807186615750982030572290373031085115638672199995257113515393988716,766317930942236244044697909804658352035905739550537837,6277676490278799311214165277099954179249645802591609600164,1897352009326138641884848920623686120248610931576777688546158413509536644558928041,28272640309110522333615652727835965948047581763518421126200403150437791917,275662981718265477641975983,3451279660431228238523986706119120555380669408504414866864466218105009,3451250037733193475516679495376448999365299261650750857947666772310194,51428197013063352199767066185984565681594832441779608519358643,28272923411590604226663366928430589388895701703217619307020656841256253632,6277676490278799311214166737750452590359419045104826890435,51427510455061044281558521646922367476817881383233289660053700,6277676490278799311214165277377252748049498915577980172486,766317930942236244044697909730911958451917906733086923,15542774161993289965442339974385423035593770646427281925357223901351992843901961287886,421299789931014981220491806195587833733114558345274078615401576663,766317930942236244044697909730911958451917907538393307,421298986952400404999427466489433275579716624186070458562536978652,287751944694438015379028190,3451202312877918549360503014274697991244889700722092089295271684389087,3451261559077628683128027863687131378354533341879046726335852429883616,1257898210547538438770956187873,3451251682232899591578924800478905263089768776736701407153428439677154,33797732151842458155242,522274697893261446858848491,3451278013520183226946853904501016617740548191247516449630525072521452,421295169984137736623449623063213146476637442962133715326835013869,51426725808363923957466441950246510704416815225507568803559662,6277676490278799311214165277129664741815862450871157569775,51426725808363923957466441950246530516293147070050483888371952,766317930942236244044697909730911958451917907538393329,51426725808363923957466441945216047218141999031250635310217458,6277676490278799311214165276515630763638111498554399570163,31585842472061858675936810783016733876226200153514018047924225843724237044,6277676490278799311214165276515630763638111489757769480437,5149771101163594318046459446713205880271182564462966069100473419217142,28272141502372123732934305688805439850015908715123610449186505845766011127,35340392484715925376301317972095778770186424437227185650899484972581435640,3451189148238784635367957237403005132814419635372864089806150363298041,51428197013063352199767066185984565615103617215069824557693178,1897311299071446528984660641404469489228757134560929598476162771781739345318164731,421287737822117265059565092456421849639156111003929052650295703804,4314012754481924484411781979015597994407522504637371911251278397618429,290413120931959393459407045147788993965510740586724734349661749249350566852862,31585842472061858675936810783016733876226200153514018047924214847802652928,4314012754481924484411781979015597989377455222042811703767347395213569,766317930942236244044697909730913581891508180540635394,35340392484715925376301317972095778760881828486544650872417378465703835908,766317930942236244044697909730913581891508180540635397,3828733714473212968107775707449202766164372152175250166318274395552006,15542774161993289965442339974409948951654457603537545628737467278722353445299349797139,31364986588964560634738898595423869060418536670619649805255204813337409812,421287737822117265059565195930177696841789040592383998686160402838,7927256305815276194811580948907397060324144511609646088655569013065871572355123507916042255376699321299679647,1222356873264213952624649346742129310625492851426467169830778092905991377458167662388261239211,28272586346429047223051310630970227741549841505158707937833920607168674274,1043087760396205887120671078446580586350935426287796040491593271091897752878758284243961297401,231609469061712949447318732516572249908112494600157958899517599165014065723903]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 288727881294994454777444792593054556692114760999913657341406612628745433474416190605607669701654087399987349401321372613516801987885817885570133960110207758818792392239840462163229669181588502271631255133221515123374631623289705648515126390416635231499225743398575361660685557250348279113590620213429537364170339436779491182597733560553292301447202475620253962255211459076191321143655903177533190043655801103061897632971419709904315901720632588589175774882784433490709791723073915265047429726160373807204958418403368627410246145731384476205017151255099618446049428249106749777780941205586353236064372046255589939352520203775411308046859106794998283269109785906387665035000264604831436847282344026183607078884050498661600190922722240914763309694551366914031333591467036532730029608598797799785373972672192420666533824444693611953490279189117147846486813418838012159755773822368946665080042882439848260339181135385421198540092012475142276474086942799872459604281143250543773915387835948379996009257609550661544302060005220515869041782256267677188436257051280803635297357601746961431731333911761508748448476246754701419171362597404813829611155938877712085571994681070161419792978264383908071098486631401097143923527296406285549612421675641404428123356739443851787885509363450786898026935343324424082466217053046255023602149166730474785374047286909871886673322654067472638126793260840960037571832343007960703931489622197014847066381992573354038490256062183800474307884535201214173174702734435573722758764345344129584636809177363660344276119475952176317478088917483450488490367165325397266849003968028636330843043231285645379852144414398484199542089923144547161480640280088998780985430062327317455753043246969181818496202096240663815554377575524896747994332831530977947447640629054632601484007865390666922655053007140013231726629666542692328319638246018745661350115696426347534261588614736239910534995058517632846217502945609449681371980687232529920133480927909726393213677571332406974286143788579479931073951038712450153179482160076211848414223527561416157631157414382535243397476995217469396977116169991297272598216759561417250736741278953783988840227652969828979420291307693717264842650480804559841628838580471682134183214976850918841073679064757160340969025973674993508629570015655261114762610314965700461496979171647319644193928943617668360615945483390794071506837526536979460793108031302226836725588479787170721965136437292561110600094129996702990634461747193695880457448114271319103678736156515898061903741102324139691996980332489203697225301714324459584862439906384621594591768090770983689285094101892385572344103309276009085697394943716363552857345158429149847209268081333143591125803998862936991276406980503043647188710044890514116060473199714629320203618598850409457301879642400008195478834573543519247084636975958917062166013208050975618937852120977255889535106783392341276719774293608385336199509743783862741450519161554166553419820238504707612322211878238972963742192950445647377858322374107211557167952953823101355583423591537875100066894105986066757684487324278455575804668609780560811739483508789754781488)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676490278799311214165277149544318288753318199378754317,6277676490278799311214166332102223040625602512655385279251,766317930942236244044697909798613722937832593677007802,421287737822117265059565092455089376140911079883901609846720215997,766317930942236244044697909808285129494749627074657214,766317930942236244044697909802240500396676481201126336,6277811183365911179985480979333291850520840478915015130070,28272869498279288154668601763020292079863107342383028379649411101573954527,28272869486759952784398029972797736820915483216299095904434418462523046888,4697640686774031663522403549123850523792303718790394680695148598382881369238984191660162229954987146603183103]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1136106069817984611329167042416280383536823976359490082258526691414790017876323446595015463315457967726001102961067819764297248227136567675372893652968085678330649586118117296492282256558305722301313739674218687565911881578547340028166764677166510311588162225461425080307605502687196563888383015896393139202138559680684763331701140972592819931275360642884045059714322919644745022898206042490337419179170399744214827274782276463753006528528009868702295290030219905607702824813305879153973799434847706744611579374909995727941803131617814310671976030948936973154399337819664360805788485867714341783658050719548449007450415814964743803102363813557685688497408356791722984564408994647095011331256434858730548598272744412642466113751287193134114678806011968229181982221214817393238319266601604727230156337404766724275671814203145022812499119002758225130865754556357239430889696699740645123764085012802713248706991093399833946408024152934595331131429422318031513875172825877374614099051741266346408876149445949686329641271457791414768147495818293991589062254424863082127902165545483451595734510826702209674609074411629668594929071284065921446365393860530060460272966091072132429033896897278729714604581226611558692774390584945270278530297501257337966074224067529799433871190760323601498859529076214165214230473275614724300652519230035896012813835577090863943269758834020988760532935055626151631168448755949392479713217682759304796025661439123965621341363297140458796256733340062184835310118271779488186430226935222874146463313158816096784903663532863689948613356902435934117877512102167260668740328460467239287667367914063268497365979335769230832327132221080764696713758909237557680650576782745190118610004397581819942344653726422074853381445653478075436500068543670287093209465412874984064890447776519557647178896604712638853631174739416492713299388663635631196819483173638352904314434506036374556682200667001380434100190513417162502310450790779485307717431631348085171445837838763362871464641455290977972123062136184693361715421032658784977556203188941962305065309880746311691931147682410270511025095285247080357730739749231660375230198179886337606256437900975775841949137036521602055761487680378865909246817893302842879968844338335925423861063859107616132298670722921233833686538256723575326777015210047820792430164883620061276302198679174793249394160715477075516128058436184150005676459551832867939923784195966949719871214458068951592618998949040608977175170915527082113110297134903119596258114552351519675862092830858768094035798032436541668406689059376051797757592177193234867610438679166028200896504642336504867161884330103670857495455263159322054744754898270977186543453358788121704774355294933113164993440035709204346152185838994242388031087688052518995314029942401725639619716433449721532106816693180431561964471424015998026179610)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93544669304472197759362537808949213678212635081845]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 118 s22 15360 (Replay.Compact.unpack 118 15360 4557552554574987543500095424317773042187318978369728745556706471323529170251610106582226916161363482941439341996568177317741491456305839475698563587661400605807515311067123754437454198165339807626092062276799315049056595747696690963773797957026744538220952968482084402730300080015893238442805757633898038518945062193715528971949700406873173677485310978098535782505147558904515708103842222864250484472889769026465222041668991816398890621133458788952444448758931861707549937458643842064770986178859248027412246088631545177997567346354715201984009297670445088487872989348220239827969733487514814530634468767827800884106879476188469082129303742)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430844208845728760227371881088883661726993785598556468412416 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15477
  rw [show get s23 15477 = 115792089237316195430844208845728760227371881088883661726993785598556468412416 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430844208845728760227371881088883661726993785598556468412416 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430844208845728760227371881088883661726993785598556468412416 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430844208845728760227371881088883661726993785598556468412416 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430844208845728760227371881088883661726993785598556468412416 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
