import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545744547843))) (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 37934560485379) (leaf 77524764762243)))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 7231862348606289805445) (leaf 1105927))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267))) (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (leaf 109411541508227)))) (.fork (.fork (.fork (leaf 109412615250051) (leaf 1122313)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 1138699) (leaf 41232558546947)))) (.fork (.fork (.fork (leaf 41232692764675) (leaf 41233498071043)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15944059559941) (.fork (leaf 24740957921293) (leaf 24740957888517))) (.fork (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112711552868493)))) (.fork (.fork (.fork (leaf 7526974222789667537028) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 1187857) (.fork (leaf 26939175854093) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 79724190736521)) (.fork (leaf 97316511015049) (leaf 114908697059465)))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (leaf 83023128322179))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222151577731) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (leaf 7748434236364146507923)))) (.fork (.fork (.fork (leaf 1220629) (leaf 46731190509587)) (.fork (leaf 46731190542357) (leaf 46731190509573))) (.fork (.fork (leaf 99516071190675) (leaf 117108257235091)) (.fork (leaf 117110136283283) (leaf 99516071190661))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117110136283269) (leaf 7822122132367603810436))) (.fork (.fork (leaf 1237015) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (.fork (leaf 118207768879251) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (leaf 118209782210711))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84122774184073) (leaf 88520954912905))) (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)))) (.fork (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 17044376608787) (leaf 32437673631771))) (.fork (.fork (leaf 50029859676187) (leaf 32437539397651)) (.fork (leaf 50031738724379) (leaf 32437673615379))))) (.fork (.fork (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723))) (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (leaf 18143888236557)))) (.fork (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52229017165851) (leaf 52229017165839))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 105014166282395) (leaf 88521357582479)) (.fork (leaf 122606218076311) (leaf 7010483411371519295630)))) (.fork (.fork (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470681) (leaf 18144022470673))))) (.fork (.fork (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53330676293661) (leaf 88521357598865)))) (.fork (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 123705863905425) (leaf 1335331))) (.fork (.fork (leaf 21442960056323) (leaf 87650737709102135901454371)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 55528357404707) (leaf 55528357404677)) (.fork (leaf 88253503491431971867082756) (leaf 95119098552483))) (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 99517413499013) (leaf 125906229502117)))) (.fork (.fork (.fork (leaf 125906229436549) (leaf 8412490009117514285188)) (.fork (leaf 1368103) (leaf 88859811120682653817520134))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005338427555) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 1384489) (leaf 97318121824421)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 97318121824393) (leaf 128104447402121)) (.fork (leaf 97318121808009) (leaf 101716168319113))))) (.fork (.fork (.fork (.fork (leaf 128104447385737) (leaf 6789194545579406164104)) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683)))) (.fork (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)) (.fork (leaf 102816082665643) (leaf 102815948431523))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))) (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (.fork (leaf 26941055131685) (leaf 26941055131661)) (.fork (leaf 59926672416811) (leaf 59926403964941))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 103915728511147) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (.fork (leaf 130304812884139) (leaf 130303739125901)) (.fork (leaf 130304812884133) (leaf 130304812884109)))) (.fork (.fork (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 26941189349391) (leaf 61026184060971))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169870) (leaf 105015240155307))) (.fork (.fork (leaf 131403384971431) (leaf 105015105904783)) (.fork (leaf 131404458746027) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (.fork (leaf 26941189365777) (leaf 35737416622121))) (.fork (.fork (leaf 35737416622097) (leaf 35737416605737)) (.fork (leaf 35737416605713) (leaf 35737416572945)))) (.fork (.fork (.fork (leaf 91882494582086001678942224) (leaf 97318524526761)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 1466419) (leaf 63225878437923))) (.fork (.fork (leaf 63225878437907) (leaf 133602945179827)) (.fork (leaf 133603213615283) (leaf 133602810945699)))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (.fork (leaf 133603213598883) (leaf 133603213598867)) (.fork (leaf 103915996995733) (leaf 101716973625493))))) (.fork (.fork (.fork (leaf 103915996881045) (.fork (leaf 134702859460773) (leaf 134702859460757))) (.fork (.fork (leaf 134702322458773) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (.fork (leaf 9002839869819446395028) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 105015642742935))) (.fork (.fork (leaf 135802505322663) (leaf 135801968320663)) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524816023607) (leaf 35737953443865)))) (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 101717107974313) (leaf 101717107974297))) (.fork (.fork (leaf 136901614297269) (leaf 101717107875993)) (.fork (leaf 136901614297257) (leaf 101716973658265))))) (.fork (.fork (.fork (.fork (leaf 136901614280873) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 105016045559979) (leaf 105016045559963)))) (.fork (.fork (.fork (leaf 105015911211163) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738222026797) (.fork (leaf 35738222026781) (leaf 68723839311931))) (.fork (.fork (leaf 33539064438813) (leaf 68723570860077)) (.fork (leaf 68723570860061) (leaf 35738221912093)))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100905971885)) (.fork (leaf 9298023808194401632412) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356244527) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (leaf 34638576082975)))) (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35738222010417) (leaf 35737953509409)) (.fork (leaf 70922862534705) (leaf 96718788228421268288176160)))) (.fork (.fork (.fork (leaf 1613893) (leaf 55531042054213)) (.fork (leaf 55531042086981) (leaf 55530505150469))) (.fork (.fork (leaf 55531042021381) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 15503794375) (leaf 13490512007))) (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 14430036103) (leaf 15503777927))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 48933166964805))) (.fork (.fork (leaf 44535120453641) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385)))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))))) (.fork (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 13893214411) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 14698537163) (leaf 15772278987)))) (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 44535388921925) (leaf 42336231399437)) (.fork (leaf 59929625469003) (leaf 51132458688525))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871749) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047)))) (.fork (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 101553901350691461298487368) (leaf 132506252353737))) (.fork (.fork (leaf 132506252353681) (leaf 1728595)) (.fork (leaf 63227757764691) (leaf 63228026200147))))) (.fork (.fork (.fork (.fork (leaf 63227623530515) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (.fork (leaf 48933972254741) (leaf 102762089264516544363790356)) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 52232641372183))) (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753)))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))) (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 53332555767837))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 105181121531399715726983244))) (.fork (.fork (leaf 123709890978005) (leaf 9298154428528259072156)) (.fork (leaf 1826911) (leaf 69825498701855)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 122610245099679) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 1843297) (.fork (leaf 106390194929471084095537184) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 141302345490593) (leaf 141302345474209)) (.fork (leaf 141302345441489) (leaf 141302345441441)))) (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 63228831637603)) (.fork (leaf 63229100073059) (leaf 63228697403427))) (.fork (.fork (leaf 133606166798563) (leaf 133606032564387)) (.fork (leaf 133606166782115) (leaf 133606435217571))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8634112179769926238370) (.fork (leaf 57731139264581) (leaf 57731139018789))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))) (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 125909316706469) (leaf 9003074085041039229092))) (.fork (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))))) (.fork (.fork (.fork (leaf 61029942616135) (.fork (leaf 61029808365639) (leaf 61029808136231))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 135805726941383)))) (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66527500738633)) (.fork (leaf 66527500738601) (leaf 128108608659625))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388457))) (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 1925227)))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 130307900137643))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 138004481532075))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68726792478821) (leaf 59930565189677))) (.fork (.fork (leaf 68726792478765) (leaf 68726792429645)) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (leaf 132507057873069))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091565) (leaf 132507057627309))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167116) (.fork (leaf 9298240007368016167084) (leaf 9298226494919463764140))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324327) (leaf 69826438324271)))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 140203907735787) (leaf 132507192090799))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735727)) (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 9372026984762365821102) (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710))) (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419363505) (leaf 141303419347177)))) (.fork (.fork (.fork (leaf 141303419347121) (leaf 8892402629997261095088)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 8255348851) (leaf 7852679267)) (.fork (leaf 7852679251) (leaf 7852679219))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896947))) (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (leaf 16577896691)))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16846315747) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (leaf 68727329415253))) (.fork (.fork (leaf 64329148571733) (leaf 136905641320629)) (.fork (leaf 139104664576229) (leaf 139104664576181))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 69827109511283) (leaf 69826975260759)) (.fork (leaf 136905775538359) (leaf 140204310421719)))) (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 141303956300009)) (.fork (leaf 9187586568371679461560) (leaf 69827377979507))))) (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 139105067229371) (leaf 140204578857179)))) (.fork (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 9372081034554964132026))) (.fork (.fork (leaf 2072701) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 141304224768189))) (.fork (.fork (leaf 141304224653501) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (leaf 115457101795695841518534718))) (.fork (.fork (leaf 141304358985967) (leaf 141304358985919)) (.fork (leaf 141304358953199) (leaf 141304358953151))))) (.fork (.fork (.fork (.fork (leaf 141304358887615) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (.fork (leaf 141304359002353) (leaf 141304359002337)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))) (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391)))) (.fork (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479))) (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3211529) (leaf 3178765))) (.fork (.fork (leaf 3211535) (leaf 3457297)) (.fork (leaf 3277079) (leaf 3391773)))) (.fork (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3457315) (leaf 3178789))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309861) (.fork (leaf 3309863) (leaf 3195179))) (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789)))) (.fork (.fork (.fork (leaf 3457325) (leaf 3522861)) (.fork (leaf 3359023) (leaf 3408175))) (.fork (.fork (leaf 3457327) (leaf 3211569)) (.fork (leaf 3359035) (leaf 3391803))))) (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497)))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3162439) (leaf 3211591))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3211601) (leaf 3424597)) (.fork (leaf 3178841) (leaf 3359067)))) (.fork (.fork (.fork (leaf 3277149) (leaf 3244383)) (.fork (leaf 3318163) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3391845)) (.fork (leaf 3424613) (leaf 3539307))))) (.fork (.fork (.fork (leaf 3178861) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3482023)) (.fork (leaf 3252619) (leaf 3408249)))) (.fork (.fork (.fork (leaf 3424633) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3473791)))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 9663807495) (leaf 9664782352))))) (.fork (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (leaf 10604306462))) (.fork (.fork (leaf 11274616839) (leaf 11275395112)) (.fork (leaf 11543085063) (leaf 11543830572)))) (.fork (.fork (.fork (leaf 11677319175) (leaf 11678048302)) (.fork (leaf 12482723847) (leaf 12483354682))) (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16107044871))) (.fork (.fork (leaf 16107233392) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655)))) (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12482723851) (leaf 12483387450)))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912449547) (.fork (leaf 16912572540) (leaf 17046683659))) (.fork (.fork (leaf 17046790270) (leaf 83572547584016)) (.fork (leaf 86871082516496) (leaf 92368640737296)))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 102264245534736) (leaf 9664323600))) (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 125353990062096) (leaf 131951059927056))))) (.fork (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (leaf 102264782405656)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 125354526933016))) (.fork (.fork (leaf 131951596797976) (leaf 138548666662936)) (.fork (leaf 139648178307096) (leaf 92369580261406))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94568603549726) (.fork (leaf 95668115193886) (leaf 102265185058846))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 125354929586206)))) (.fork (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 94569274638376))) (.fork (.fork (leaf 95668786282536) (leaf 102265856147496)) (.fork (leaf 11274936360) (leaf 13892911144))))) (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 138549740404776) (leaf 139649252048936)) (.fork (leaf 95669054717996) (leaf 11543371820)))) (.fork (.fork (.fork (leaf 13892943916) (leaf 116559775957036)) (.fork (leaf 131952938975276) (leaf 138550008840236))) (.fork (.fork (leaf 139649520484396) (leaf 102266258800686)) (.fork (leaf 11677589550) (leaf 13892960302))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116559910174766) (.fork (leaf 125356003328046) (leaf 131953073193006))) (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 12482895930) (leaf 13893058618)))) (.fork (.fork (.fork (leaf 125356808634426) (leaf 131953878499386)) (.fork (leaf 138550948364346) (leaf 139650460008506))) (.fork (.fork (leaf 14227767375) (leaf 14228774996)) (.fork (leaf 15301640271) (leaf 15302516836))))) (.fork (.fork (.fork (.fork (leaf 16107044943) (leaf 16107823216)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 125358553464916) (leaf 131955623329876)))) (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 131956697071716) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [7, 1, 13] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [1, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [6, 5, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.upC 7 1 [6, 5, 3] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 8, 42] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.upC 12 0 [14, 8, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [15, 12, 30] (by decide)),(m.upC 14 1 [15, 10, 6] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩,⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩,⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 0 [20, 23, 17] (by decide)),(m.upC 21 0 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 29] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 6] (by decide)),(m.upC 22 0 [23, 20, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.upC 22 1 [20, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩,⟨(m.upC 25 1 [24, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.upC 25 1 [29, 17, 57] (by decide)),(m.upC 25 1 [29, 9, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [26, 31, 59] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),⟨(m.upC 29 0 [28, 31, 13] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [25, 21, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 28, 22] (by decide)),⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩,⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 42 (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩,⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [48, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 50, 62] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 23] (by decide)),(m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩,⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))⟩⟩,⟨⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [60, 63, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩,⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 5 0 (by decide))⟩⟩,⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 7 3 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 13 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 16 3 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 17 4 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 20 1 (by decide))⟩⟩,⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 21 5 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 23 1 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 53 0 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩,⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 19 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 21 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 38 1 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩,⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩,⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46182978195469,81367350284302,151736094461967,151738241945616,327691245096978,362875617185811,327692318838805,362878838411286,433247582588951,50583172648986,59379265671195,332092513292316,464033908625439,340889143185440,464034445496353,464035519238178,85771840229411,367281180872740,376077273894949,499222576205862,376077810765863,393669996810280,499223113076777,499224186818602,19596021803,23354118188,27649085485,55572729903,62015180848,53959954481,57720410162,62015377459,57718050868,62013018165,178140481753143,195732667797560,178140479787065,477242008440890,512428528144445,459649820430398,512430675628095,477242006474816,512426378563649,398961164933269543421546563,55572860996,58794086469,63089053766,55033827399,58794152008,63089119305,63089512522,63086891083,34536232497912903700557,178141555494990,169343313154127,239718501879888,204529832726609,521223547293778,21745864788,25503961174,29798928472,21206896730,56109797468,59867893854,64162861152,55570829410,32174977212080062009443,208931102888036,208930563919973,477245765029990,490439904563303,208932176760936,490441517404265,486042933760106,486042931925099,481642737930348,34536448719079703908461,244119770468462,244119233466479,244119231500400,543221297156209,512434432610418,525628574109811,543222907768948,525628572143733,543220758188150,239722258862199,244120305373304,521231599505529,552019000922234,525629646016635,516831405510780,552017925083261,33021399166,31410196607,31409672320,31408623745,33021464706,31945494660,26576785542,22281818247,66311590024,67385331849,65774129290,65773605003,65772556428,67385397389,66311000206,66310475919,66309427344,67384742033,67383169170,60941766803,60940718228,302267762492004626020765845,274910391472278,266113224183959,266113223659672,274909317206169,274909316681882,257312835670171,547622563254428,556418657849501,556418656276638,538822176313503,538822175264928,538817880297633,279308438048930,279307900129443,547623100190884,560817240772773,560817239724198,543220758712487,543216463745192,279309511921833,274910927491242,274910926442667,279308974526636,279308974002349,279308972953774,556420267085999,560818314645680,560818313597105,552017925607602,552013630640307,4107749085576597685,379611858025047785011482807,290175846595386509626740921,33946116849130403926204,35421892403824187412671,295012731564574974149791937,162181069680248262223061613017412341959,2525699939344351588941450088649,27451673835331179581644,295005647204103767823323343,218841991844292096164040916,311907879299243541086212310,23909610725211147210967,2416152793,4026765531,6174249180,10469216477,36780085471,38390698209,40538181859,44833149157,3490025703,4026896617,7248122091,11543089389,37853958383,38390829297,41612054771,45907022069,129756063437046,129756062912759,402469848453368,411265941475577,398071264547066,398071264022779,411266478346492,402469311058173,402469310533886,411265404080383,411265403556096,31289353326164871090433,33650536567599693697282,394124871286943072905269507,33945864629959086248196,191337842970885,200133935993094,186939257491719,481643276636424,468448598135049,481643813507338,472846644646155,481642737668364,226526510551309,235322603573518,222127925072143,508035851194640,503637265715473,508035312226578,516831405248787,110874169620,86178107669,26714110299565811962135,257527913381994995692802331,2079965361398734984301899256093,276870726549865660946780447,111947911457,110876397858,114094936355,4209126706414113260082641113380,494455678061052546466844966,2297839181240535331792960917799,2139382855178826834701491671336,116241895721,116243075370,295010370147117758516138285,278084965896596592349352239,19797493857452180284986300823703860,31288614639056880046390,2416750342639168027681126224184,113023684921,2436495720376259463441191375163,297423793991242605182685500,28042366043830084112702,229723062631056051436032319,102284431685,110337495369,484784271504135513069195595,3819501137640591693,295004909280271238586569040,301050571450086497807700305,308304126367774272855937362,2525627403204806843238224007507,113022505300,27747218134252147839318,255110504842989654262878551,3783299521305122794240196153688,470287788290532664729211228,470277161668759962972721502,67797605706495997883648211980384342370,1881890119114936044387171766630,1121696972879479797572253746692960312824171,83086648552810605844948581005076337005,27009186215327559356782,102823268719,461828407236833154376339825,10304702164991478401066422056653172,111950074230,3793203041324257920268678074744,2139382855178826834700954407289,3525797111177821447951515521402,114095001979,2357267556681259363553881133436,2515715411848028972333639930240,2079960525695456527984223687041,302259054529800367040696708,34536232493505190302086,2436495720376259463441191571847,308303240906033336071000456,308303093296051949375623561,37634654943360616010122,19554471362786811105982609728344459,295011697718145550341771660,24339961177118580614636569025352077,25475914766626949163754738743677328,23041728504950476403144989771960722,3109780340941191454815375233427,308312391481982579375968660,2050233034920795848607724900758,2357267557714295065874019062167,4594126867935236507,250271259014801328384217501,3773395991840173693417729036702,70456386216624323759461067773664432546,3729382946277003686,250275686881884169804550571,111946928556,30551231273631593894324,115170382261,2436495720376259463445487063478,297423351269384840449135032,461828554846790351815905722,30992789678531565930422283925426620,250273620774712451441103300,2228560484715746036546330726853,70452816175774495827795735522111001032,297423793991242607867564490,479958604479581744309408204,70457359891139638563532955323616924111,250275687007998150288773584,110873776593,24339961175909507221069350174233042,696982703574227489305465605738508566008276,84567101910,308312981777792938081489367,302259497341767518455140824,295005647204108173386584537,4594210436187886046,696981374102783355927101626065835537732063,2545513032866859723422497837537,2436488466673677722497690833378,195868859424670205243167203,227305210955793596409876964,276871759909884336914338278,276870283918123871910334951,30830530399284500837703066202313192,252573198010793134010342736072371245549,116242878958,25475914766626949163759140548284911,3763492480676610742045980365296,102283252209,3773352469772257303686535320050,3773352469772257303688145932787,696982703574088768684406086027454928884221,3773388737842498116878146015742,30506011840789780536692826153062911]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 65809727793330576011025786612171660013724875565653416844025107242233119437034007126316846485718019727035562073213311920860010259679145430723184169021766167630536502508830816183121167867172329686485400928519280983442014058691973607194133769683806846140597136062191180161783794919129955696632379242953900074483271754937640141193673967143871985206334382096873732972111596972421458025403602701948781585144231972922878706152383328196760006843443208145768047466105226408121624197145841835656510977709189330044237659066853392325860708029646078880729254182476464366252321816064036952200009424595624022984731730100829663043595082307485561424410848731241899010758360364327336345023555312398973004849551064991757042177560465173342865886093389491689540429847665627345906881775820807465353276726507334465160408925817320445681097512567655818979150900629618464412670724879257284576322816960138000300674785263363715328687165104301396182833373663097323306018033221106547709079318948557977277905263905797299450295753939305498357861946840613073620087795741920782327196812942457978648185846076978754846065116026950870432697040043710407120066981637071100175885861735574883607889034562375109223317522091709214429538457052270073118499886550000589424305682899665706386161448478333639994932837443027967897693072463786704802566361727615032169029831401484192525846703909543419256206235538576851592307572653324692440627324736874610965016838079946438428262747193435813147176527802931897841687916314733905825560328632393319784568212422238080158271937843520673761204365697612250197738775838818255247912893904835346561321060069134552798014574834307148463446395115077435161122176739811427896360840548180449980489858747283264587641584398253449879560758680619423296868743531127023032596227462728032134172915717999059073800899800191163925380834426126476997687512274853133548037611942281153788896255751900708806388798121628627773488552576012019054836435414514699730662027137643330793663091523941876532281131144436637592535391867993656058797115960135068707139545993449829783712304981575660411859161908156239643376419954985343795489371177262603088717891460966091942572809485368303285075880135485892303915693816820198508620808572101772860135076439653986802206406886677896199839280691450859050049706397926645798928653392166044550258470525456553668775629479345355669069480329509682268698923323852956921732693252159526925351235396403404444594947073037685534048332238458947077103147062400723568721955847322437961176260663849460870224977750527798361757244454042368505628306128911609090924040396812435499979385981952208349579509655955790827713270430249420679181764436980365651145702341103304239158411314707642847748310255094666767768515313024323337156595922507721628702830388963102313385938055695959652231643645615885825511764557945197863223130757071817180612240371350458526736341778815404871275031659228591949025163361189147947583928458630698952773612838774848118115427252670084083724410204603870713136952406759674913398990562328469612370514912984865596565804500169901184284296156816012596984569499160452413909893341207714216284445201308105550391431391674183733470258966834545110076294585472616054036018418119735081855658594030697926606497373944685678426066574513351397351140002249189886819119770712990569846431145415891416284191537723608074671581791878508868935901361820792312157458654759944685262843419796488797169774106217606739966621462510290068035482502418933369455140057463325490853226943755369373540696543126752687382677375641260080883492832150151435507830904276537799225267132734057395690553215233124353394589204942989522830683370635888140902768582397189420139524157964032869867526370321254359692579124729840653298833269221918602850549591928142956878939157695966228744874860230253878086957401775153461903651740395541115498111270840639469751594773151366282169422735090757602987290005529668929331264917212662740806239147569076111326828117563457995656623834422563354347919496574476695908486647939321181889324089541157024605884211116458730852595233952444856788781912961543006238157876673031379528866776662801597101627676516089868781516117282339312335720957877869251042931780598340410920573388091752460190307400420869074215934011470877032450)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [85080734083956028483959120700346536449,301050571432061101766021634,2436488466673677724694029636099,102821302789,2060145021257735339904967283220,250273620792746638210929176,250273177998602546657006105,4288379048182891887775764714032,30911659965154702896478035426972210,3763492480381408725488492253747,3109780340941191465814249509636,25962752021863695313034906650448645,3763492480381300654490599134047,3763492480381300654491941311328,422945295297547711463428528488986683874188557988935459773212431201,25962752096817538850999688806536052,25962752096817538850997489246409589,957919334897523449077615805425311681830241648920925059,422945295297547711463071705668798029704559628344319465159434081227,111947453388,3179160593728676871368181158862,127827372009147336711448909207439021297145417417440691447768167305800707271422441100841983]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1745451328653970978608670274051885008347562598636294672306433733189318964876587279306665137994349445248755338578669723321414824357971621968898886948846518339195544481950124420820374276240647515717537206959984513473779804874974529368521422687588939033470862546510893035801615781860948754823289470762016848765767000697474038089241599494820972062175331168138813713784303737096023890081155766921202924910138839882221769622720909006088310888918254361892970525700788757389365321999139420434254482495696951144868973171868687826060448388711958586015486395889543628145138674671006360865593219619757371260402582517273025485513755201521934232853192215132945213568661223768373899532756339387426906812990842082923994615193651758736564360220855296389850400206587492160064657460235491033865546459040149782044034895488730143054544290637994298852797209290557591962562993045249191171675097890980468542935446082896904685614474724584891666333196747972859573391732833700427144415782306858023001968293965125002988566323441237754018390483188653694944345692200114270031441933259334782388909055664604211106030209820999660795098623889065985232411576202339564815969703377783189826969641567798780078920665512978462891618154305870599477083416491291245737837877596745651098376008160916946137578856360768877622364923464048264940346882487918603621672647058050634752592599050271173607688824713836211159611036089824108381646093680410091596516283098233000633175513932672246055438224682646092573259315694996664720320869801538618589121883127404591469048107237959310468199851116317585945780122368001446947197524093001567441888046959941677863722862422930204987261348015345778717993920935832108517958251186174062835697153723512578947388848001844870336581018967300540014173291622935616758082784310158551457648581533722072132845349527958813152363514479275576630426860175264785033360658291935735473868581432957195191197574883808422589780328245270870794948636568384471143624771413060860475388038363234346170822390849629132477851303902027081800720706083059525318629103176389726857142408735078827181236142789064364296831628075188677032758851173760085163111044748906492742308119510437875778143137776366076412904483716041553551318743527622826881651351573575921787931705028412619076026899798343895398355504157799945806830582691385670146464044089367762060371212355876681939740906907668593362795536076533666545769256344321892672623383132487906761111268585877989355279474200708084010038494910036185129370670405628877793436394267731880903467863966681611130093553404391554251521654928196965437484502366566533931909571596053130594420093443349737997855932792911626436277232113364294403310086101375696444584914930893272560944228384311161713635904434405073954168561335125219829401894839111511365254860181592128785527586541456688324283329061824830581026606732454232396965835704760775408645234075307977658513229750)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [67798417171261757632956485501488141408,257527470516024240295744611,305885979580639835958940772,114094019685,110873252966,86177191015,295005647186089369313842280,302259497341767517918794857,2476107384224474260752938898538,2268127411667032521142139196523,3793203032468739777816115025004,2416716485041508486718147040365,1822468994867658184605565195374,37339633152170875229296,93911516660992671253260540149933647935903435232373,2436488466673677744486849549430,305885979562621037255627896,2416686261748444168401519416442,295005647150034184015811707,36749283289818937463934,34831632655246777521280,2466271563903663596975080739969,3624823851101936661010415195266,297428516934256594264888452,2436545287220325404174139561093,30830530401702795198825277953578118,70456386216624325530816945786311742602,2228553225847625515833628431500,379620269776376397172642959,30992789678531565930450872033055889,5709682307680071592390374242083761383137514657,116241962153,85080896432399606458927044153314350262,93912141179852239569400691161818467260778717942998,2436495720376259463439580763355,19959772940113096557003625862894813,23909826915584906826975,302267467254038449236808931,37487134778853996598501,295011108088938300936131814,2545476756236518946122540258537,33649779844097590301932,35420667275173707650286,23909718829193849738510,20852545587093990983670891913942309,92816594787550148581474041754013392623481943725350,3464761279871864503650317151129927353791628808230917925393254887724383,34684040540910610683233,28383405286198632973906026085071923601247229932551412824435867141421307236,257528946796050265823352169,3773371812585659403318149387626,23041728536384761322409794609124715,4540129834176255341,696982703574187872805471228387572096931185,23909772878986988361074,32321614270791040505204,3783299521305050712447506158965,696981373615698460698393135481845781009783,37191986873674107360633,10883988785070938412404112206870525955135149438,8578357874269979153925242676431044481780724317873701558525673197822370832820897278519460232074664,15603942081264207238250442228145224090284951767594084051134933483476365341485974853058,575680297645285357929712798132094024969400469452644945000650932170299254317476215840519826870162384557545,275657520292891222070826474,11240817031165675178112768568354658414991742445,51026462609760600179351728511868170592758134828204840444663293,748378731324898043204839477437473563951321477217064447]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2060049929603115764752187147204769008630363676238948722226041328217932335091812692141443551836064683768553605625225510700721620877894421528461105814289289762227409120744750029004147229222596138579638760902350094626696269188414261559939471620141252097861103193059967922070726568178935565167200358799284931052208443663108620640329121850714449879161583145490867007209948826331067974812543521995086435681482101348871514062254355873615915286585823163215838743779529907040178012501450847933152290645275617894686529221960360199696246151021172511811062097703819833273147898719368646151881365684024584328023228912934312841108166123901722780098048531344101532541229790607262278491092766244079811559710307930753014762629884964676395333715022290961719417667478721743253105237316298453145248697105453157130184447749795750185374232398557978502920485613208589644642502901106445300256288957833363345888339120986468586114509673695363982080356757529827574448581213629928880196569414799684812136055507707325960724424434044219649055072705301214204104818860730794175525315703443971143203986926848198989265876567346456195449267220430139449665313123119138704138786803783726475302972690353766035740310056426167065912325155983969023146092389111849736594258821232640813403996563028389577816151378904028382386115217240825291950973220731775689435669758388368507235515692765550956820230379173797986085812433158912711147406957486231907062196635163878999712072842247649622009322976115038609418994120660009131849405055352657824354278154125691153024028026369800990105226767780724135501997780426779703676178674336021155264128466748956528822482886551774162442415291195269584224891787771851098797864490813368286740359262391423104277355422162313248851757946552851653446617911994832807376780567492098194232790718235849108939171237273652516268460239832314002606426786566596335812690158814238567352829515283336755936950690611611008898475256764132515034616714036147478046744978695394686373185036559866006441067727575278982795163862823125320052443529183168793834909960967843873722214274719174571246874333718976088566861444253830704282421589744482618002206417769646811602527446977799508785431216542587062590774957274611828293206046715993543255813457181965674861091584974954360113033664995504852442596724123135314294429170328251889509348188766526352198020106020188700134129788668832028910570259467519319665076773544708140686080859755785057787420077453749057011342488484310355136852287889698544228572439076124306529703210852381209838466832837328996216089765338874317597582816032700892169784053573137933986574824108099678520097746128088424026748866047988409741080757948219838762171901987124265046969850930263329768247367105961418623768329034892182179617572374954654507347678651823552750391004148954127976610582266335320880462568394373625787090492057471032274288249105698477277773555771533769535963615795267105359917612562120998626393062977570772393796277227328674755680373639602137519682553185344316978739023871282960369714657967924252694284552579130392540253345532311209258087742966764)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [24339961183164980600127593654916685,696970071039894946381681397786508253992527,696982703574187872805471228394173193688656,2436488466673677744489534002852,37191554706249824999089,34240472037204135483059,3763492480676610709047746139828,37486702611429177890500,470287197922664710911760070,459410703171527897864083161,51628745608298448484510152654764206988773298982217005891753696,422945697375418606445276422178613337856530510362436734505540556514,422942885233841153212294223744951740821976096507197614618078779107,51628524928948602813805107430379633356110947121868302843811556,422940876217955938466631522462633884243031397329182776428455696101,232513653047114932329022229263116487053813214089130024221419858450113880823526,422943085953950169417295605376517906255079823451273804975518422761,32174472690159777060586,30108185147923100735211,27451601799733551109868,34535655966782998517485,33945143970446965806830,34535655966783267247856,27451890065298370402033,34535655962384952006386,29517529023204852635379,29517817253581004347124,30107896891158669956853,31436639013189729228534,360275537912893099765470967,442483380261475680100226808,336094070185619924984600313,319167042423477278177629946,355439244482730615270086395,308303831273901293110204156,253902021312832249476519677,406215605402765844656953086,324003336069786156507731711,295005647186089374683272960,297422908529495076428683009,308303240906033340366493442,279289906697023172663088899,297423793973223807016081157,1257898213499540007081870235398,3783298311641415378067088447239,454574852247050402700891914,493256788495342665231177483,493257378863210619048630028,4278468280955347790035913348877,4090301392622498481251604567823,4209114615680069486109910996753,115168220946,113023031059,105504937748,475112864947218479671547670,475123491568991181428037400,484794898125908214825686810,489619974782594029768021788,51628623008664679910735334855752559818404603397285883243566877,51628623008664679910735334855752559808733196840368849845917470,51628623008664679910735334855752559791808235365764041400031007,51628623008664679910735334855752629144255729198195906769229600,51628623008664679910735334855752559777299796518120854567360289,51628623008664679910735334855752559801479641922681074797680418,51628623008664679910735334855752559803897493561910333147092771,51628623008664679910735334855752708372418243462533500313179940,51628623008664679910735334855752559777299796518120854567229221,51628623008664679910735334855752559777299796770340033402935078,422945697252792020392384487016310204404370517396335817970456368937,422941679686981057828743863138324970002659950087716828933673195309,30255578934535570724654,34682797512225863112495,4863953572553266994,6302295194155258715833623774158730511535114733220480849717,6302295194155258715822989787814332111567124378769911879480,6302295194155258715833623611780611438550354835252154636091,32470161148247404025661,2416677798529620899475105158975,295012731564541987458783040,422940876217905047152341189442162583522530586471681511902233401153,290167876593017188353742658,422939871072418852045693326265256686749186962057719438301312489286,24795342688717003560780,2416750342639167902335458449234,422939871562844364252020073240746953581946443758635133604566308692,308303093296032159240263512,2436534410725430145565474789209,2416735833167861145145346496346,4576066273292425056,308312981777792936201656161,30831778316589461103425851427264356,232514647343451029049850027976082015614391001853947430318904144034220529424229,25680461966938727683943,183777976401605026627983208,422943086052041860674414697480455696208942716228008765929022199658,27451007124446385706859,2416739461273719753907621893998,27156778182317086840688,422939871072418852045604123284462564256620819184628844854751696756,308312391481982578569746293,2436525944407211570107343935350,20852704107498876407818934840203129,34978161647371867461498,2238410805652363463629657446267,295012731564508993519982460,2436488466673677744489534297983,51628990822562822698014490983347866682621896388186540916774785,411048357058066173695498115,218840368692951995351570309,2228558066273847025726294824838,3763492480676610673863373526921,2387020430027524740010880538506,3842681951956134581177951197067,3763492480381300674281539540878,2387020434898185801986774013839,279289906678997778231400337,36306615475246240864148,3723985993964926174641591162774,3793181271361012626553894803351,3109858921414632362678089488280,3464767862292122637469994877965752110168563070630223082687812648998810,2297837972314715717163786213276,159526183382859106899611762777817356190,3464749760134759722013779359710954625093925907212248183869122297108383,2238416850724183394544560215969,2297896001934901052658784933795,2387020430027524740010343667620,3119763659953010982540947658662,2228552016921805888008971622312,3464759633764803594339184185065287674450165349896590815504123911116714,28383014330763827865434252696521398311420792431779340327019902859387770795,3464723423825353321661803480040965346746521160540165364878344448808878,36455018197933184128944,256315592694814884812986289,6302361055631177090207885445797639807316753818616796714931,27451889966313866500021,34831632655242214119351,2436495720228595419067758450616,2357267556533577324573147830201,286547741313379242513242047,23041728512206245164304390127392705,297428516916231199831922626,3109856503562993133419739551683,193451598171349688572155844,28042438110221288937414,290167877673984457310771145,232516414406249689051253992436470557682933898660006048827916135186800655112141,290167581445112009000785870,168822178809387606603971444087015479248,28383081742146617040056363942807610343268810631111417877771187561541048275,259947093583189105867266005,2297859734160186512993977931734,123626479682905264308842688850356738008,290175846667452899757823962,252571818262182395195226978814201173979,232514426487584386797406568046223558102881118616554030840719615303410084911070,291386101481408735602808800,307090477604956506113710050,229723062631075845329590243,25385746407323602491365,2436487257009826217531498338279,3892234614885201898028365322217,273244834714925284021344234,28383337874810620245299053069451849393392904091100553931951573646273583088,3423140386208716786,32617194547928806299635,10323273131373531958878941419881065943535282471914682128378,51628524928949698583172180438985434260583283232960703087155195,73112570400034631188710815706995169277,15416493386690639870343117385373695]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 444033199076542794753727682573128440807913734387841540000938584745671280486633454477361505595407072229099627492591875270479008032649827364235784189668509670104905588594348740680932388187639730050062318506529734469629116898620585757069352430817876875482524484897544281418576598440171362702193682709081229597651239967479779558939346128669789106108865531210162213836095894819277834720506056525894089087227290386645494206688276991661243443625914026506339584575592001443390233954761543700924173074525576895492292405618869951260558025759274463209556447486218737523730350539204050070128660970415754294240876921670370015192704297081191119701117492120319245505385416421793101555514244627857471888136090847359645144024870974814431114109307372557615802722349813332928271546946447003107750462001252794356051969788781542944120865501754617442313919160584727270012933121376694755004172251387397208236275513937331220072916130668315111790474508141226456760384502205223131773705866550498632120404430745517526090637934561070192144513624368278905964022811785014438035591904125878740308568976805027380427244287482473623249545439999161711903405164343862021758916806385564401750027606388249783773043335993873778573838775024221331321810950253477074257969306342983945374413925579597000199824337821054031852667884362944071914511520012073129501343789912679563726646096717967994236550475308650214417280032238947552458676429067775475409055642571521138402947176676457262485767845415442452226199989885454108858398335488404376567491382596069565509930144373329256970374199215447779559878961169925645089088942577851971515526795715818633520921270850224339864835838151936601957076449593279542021720603183433915572409030774502642430992566495788121923571646323541374565259533407834079331458452682223019123514283686748230511591234971096589860232155921221358249233604234228728267054200750441386843726594545281999577040292252230554205480693021979927985172839457346993576049363929402252742907356287389969110918222875481323546561883889925538607514954924084013798784498566235472778631012942355269159212118715502531105876903296939881047652901825907787390028286299199726659533619364569338529604613624571405936759388462092996310706861591135873842760438647545252080785020258708964596549990592320373743116360835635132030036060086620643276563889305946976158827438344291635161211421172813522876151562728340986777943077935370778989973183188691908342050904413196999774009661915510431048226253853642147860171836930591452578316622232932460065819658604163492856031498214041663182775903621430003229359818050489632202762147178432697361403501391911986613183032307940517234032111938558648616900201816657938366111197031810887852329333122094975167958035151616444361156786202320488869818009783892278379769352131229199788807308013772576275056532539253518630462649337703403377306804056636360400393657275810434797904939184122038530730636711749628893695683065981914027417919203741980892921118994045509372799494655818847915603015522959510680726188274837829837185335672276828683738257977977386728248420491796281481228313317350239808626545946722264591893114865404352522853265362196952868206880711951863047143100679683291492952222386908682802938159214363261155211152681623581540017127496488067922958385866028784060805492817802026554148174484535959026751526695289458678190259211082527637665763874610590753215721282558190705230797002641753085543895540196603144416142876222125298805670664199353726900958435521638285429753295797647406542255144461143997278232571715568710963304578317228541792273463445440164955140217041625178005092863801783557544013889462289608709619131689222688)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [17525824341162468728607610947966980,261155133526676654541412358,222466703393909317098969096,2387033729982806295956517427210,3763492480381408725489834432524,28383014307724353557803238358533011406609888881059293434553678199086028815,35273525729731649312784,232516083122405290420051204011430329946156212355275873961698043006016249829395,3773352469772257303688146196502,3109856504005751019983640270875,696981374102783336583550101968689448753188,2386967236848289425798196926505,422939871072418852045158075712720113405625494540355773596760447059,3763492480381156539303864473684,297423351251352848142473302,36306507388855183972440,297428369414349415783274586,2436557382677474330519436204123,28383135662045174478520942970308417908990926992163179176764966067229333597,297423794045288006176938079,302264220284781517201021024,3525934928721257509079556954209,422944692891994428407571147338610247417682345654267587768353724517,26714002272539253151848,2228552016921805903403476588650,295005647204103770776639595,2387036154918913922263687665775,74445774203715786664649797383481399409,257528356446190115056556146,33797732162838648166519,67797524626382444011397843746247809145,3464771153301237279882079187904117224869573038519805989076797695629435,19959713518990767974763075358464125,281709381649664939238496383,149555675508627120747522684244203804802,256314707251099346485909637,226094366260204621716723847,1260165177169609706096111527340017896493736958324054153,470294576908542163070752907,3763492480380742148762907875468,243021246520722781740603536,4090301392622498481252409874583,1822468997523502790700264855706,7061710190710069403,37192869922289237235874,290164630128293160446367907,33797822254624552360101,276871759909884328860096678,273244834714931881091111079,37634654943364911503528,37192960029470452226220,30698553024673011177646,37488323869908681136306,422943086052029885494214129642355358714926013087686765315475019958,51628402230519879400043710413988174886472885061565218821150905,422939871072418852045158075706738181776401300078880162880473176250,442483380261466868974721212,459410703171512495842433213,276876482798848542256011454,295004614078322860752017599,422944291231055126262107444465976363428337384644085466443138635968,291385954105702490733385923,459410555597559907776633028,259946208121428378947197128,279289021235282238562310345,291384329711228145885452492,1881896165367509749794790807758,2971186667866548685143282325711,3464723425432413986516882097817857817447918472955813183857907481876691,2812711000024906160493820418260,8600633083084024112648552952436949,20608176124192823071773857920719062,28383108702097703466480293950955024182480605299872316299237664556346939607,15091123008167146522075523541244120,3464762924171218291662116599464421065667296102383164232558370590988505,28383230021853286442138014459994061261878416416756121668948369701832923356,85080896432395979681468193672747456733,85080896432395979681468187071650699486,85080734083947566003203784101304637663,70456386216586847059251190246918002912,14274186705065594804948363146619334659224279265,124232813523199499542396869181042300533244967459042,1842276036823921285408309909735,168827047389984012901430494743325579498,93912765600723781737939255580957204270501462841586,2436534410725430145565474986227,1881890118967272017599482239220,307102578254860852318476534,307104351141907755173976312,461847149182795861154797818,696982703574088819461061451322748981090555,17038640560222510199717403774598069585535932669,422940675399764209009113822956145608041595559890774175543699871998,290167582454021683920017663,307094610036051128199584001,253902993706008952314042989545632241923,232514205631711165740977731685860266745141946994419995370617319666446022646021,430393531643407235837729032,305894243703966059134753033,19797890041790804217986280237177100,14929596692195906993152298375092493,290167876593017188352825614,290167877169581299045275919,2436487257009934310518014187793,296213834703536110908840211,1822466577016127052733388953876,28383014329115912704887228938743833966130025156597594688223806661533276439,1842265156787323341012868405528,2436525943521749829174854392089,2387025266911683102404143880474,276871169560024181851691291,305885389230764286928853277,295005647258153567937763614,37634727007558166059295,25680894486230087538980,3464723423825255235958319728775878460866712436002249298698663394973990,22433835009961551173928,37486918810581583501611,308312981777786339131889964,1372180684819442497272825114518492808091949,2971186667866800910915966474544,1904761800288783396779903789395022849349334648424624507713907259046057118641592627,2069076316738061166547399852491743299541300,297422760703314519340652854,279289021235262444668557624,301050276284162521898817852,28383418766171966549225925976519613666278120687277475987877706998150502744,2476107384224474260752938998106,296214573077765996479420764,227305210955813391914637661,23203720390355915493850629102049643,11463808170204703465545984445406717894730291584,3464749758527012505143435128616009190566407442993948558446580707793283,276871169560024183193868681,6302295194155615560429890880501776635196141765894124968380,51629088887299602622031286183201136123034660477515240653035974,127825732570988721274571876687127474700907979870515953852964254223594484786247967508371967]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 55867986458451775098282792663346586389931086344117279951522565588473486388499150249477906490713250040508992974208977410227611761256987327418149863446997093707015388131246785704250526485303042727700260259271828444954303900328055385425320015008248662926636878814992360941136162043604318631419176044834179217747671549219166030147650729439115992915504362636577691312488880596245311827647662156850865490480315266270027410300333422980377570728437703904874147527225053842639052029234476077555271207003315510867450808578688630799498298912444686782537847566930317820402380461150227050640943460086043654346095405703748091116747919069484626915837778832511746157574494967815375496104036292813441844313066336202393164872968512184104666216356192029393534494682813286116725246038904480048507851682884639167665981108619379076690608642024152386841145750833742677595061869994481747465815912674653262694179194730424852121134523320472974047154179875157926026094470570475810163893693581672105464103138312701137199951280247035675538137325536615301537325289047349370906284909979038075774558452563533329203965812270208152186658499009371254038858778291814697112481903682903268308647735516324022775901164749499462490337232452406783455148561581033910974267987349953888952159792662054337070383326686708860517751732551319006026301480698174939341040718202219427513307768609518444425026288635533540584770644708768279628402101862177868271797724124194267924789495078535069776734632100184134129619739566456506778218157108312879645215040336421316303915457880718618204913751927956073384419016864226868861061941883025699004156399014335609900724104688677685120832512557206149090749325895249269372581556527590565325153200848822726035005948864730147268827381827288149384676497672001913559737304653786654716822820204788018821579372746742960484627985741025795738726767050312665682075054597217338525021417873396277302241821143822598720374283785081725418922579621127494932009011830564077960646312238706957137335993397092131776727579039518133748844492707346547379679449242471987004341380196125284272727638298106960002692688477636922030121552748265251037048491760372263634174045478266992045014429924392528900911454868103510345961879254435102915078748239657448273988893493145029040491686126980629932553337156448535123453943808032974762382385387929021497697873315597964760438837499894276943847272989388619529060757056011250721473743171901950074200123557266703192269415609531558197212863652455500089370514283621422213626438396882472315380407967806438169976358940888168898059808662459431795666290718378194077266703315003809882097524457642561589476479697115158205814323934701030194906758434905745188563331125058710868897521373101619390180730176603660217696661386712401026452471998197441475768244105498482878851889242766258565099829482339478687266672619737628684887606854438057331543608672425437565833425846291383514699896460227825113239001032115666693835235075903554326630753493304497001807040052112175750469627921660110905974274509574595676809121838831679647932668477314006313745797013536479838570546353295433640334248194282054311830944624469218966908312094783862002939303391511490727285515571551830456813266343482175775743813496626694397178872291199429311017793428362962346710858882563045884446669088679882868550209432507544395204900223711126944791931392789094870893248713266828820893467285933621986981011912482681051927558119191217712810315847813411907148139631253585411291302260831397164892316)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [162184639830051325739460424228714715688,28558900518836120726630940724337194,302259202175839142352951851,422939871072418852045648741108413968013360870087920409004366273069,253902021709162212166834734,307093872184388361979370032,24795162489738342734386,232513653047103413394773306894988955373489051037525270095376729231588268841523,232513653047103413394773306894988955509620609594307012820180419646352049510966,673062992346603791120782406685998303427428914717985953460223416889,191031531319292801675958842,232513653316717690009643209740858435768686764704495168227060182818904629975613,3109849250008075445639591139902,1109328481019049873395005069890,3783299521305104727055732283972,2436495720228649482054496197189,284124281611710407660214855,162181069670344740432912873743546358348,232513653047103413394773306894988777081876297081509792781325048697408916167245,646734919429464494446302899765080695149625059781339908881000831566,640152901200179670277683023034851293129694116318805589427606395471,659898955888034142783542653225539499189486946706408547787789703760,666480974117318966952162529955768901209417890168942867241184139857,671417487789282585078627437503440953130450331697596313804399876690,659898955888034142783542653225539499595571180638161254760959613523,640152901200179670277683023034851293535778350250558296400776305236,646734919429464494446302899765080695555709293713092615854170741333,673062992346603791120782406685998303229348833631477186694578575958,25560142365190509960446700694748670806205914009936858212828794319402332564674117311064,646734919429464494446302899767739881773465323831492896979896146521,232513653047103413394773306894988955509615957133953540387153931543090150120026,295009779797226828402891359,1904751845761871162529983077230262038028540161385299478211407090287819143292066401,56377825827973983312482,28383135662039951316810031369965817535905167539531390293894794343373871720,295005647258153567938288233,37634654943360616012396,20527611081954110936488014117640817,227304768017763045266856562,308303093241988962637879923,297423351251339651318585976,2416686261453242200233012402809,19878583880573357099700322149079679,11348478276731056300447947281601571199097861269643370751894471817377431830811115399296615304075904,2416686261453242209030447602307,2386991416988733892787251747461,1822468994720084232015351913097,4040782583748739252703300098699,28558900518836120564490359022721677,1904756372534600400874453340457869205754357229664329650353388533063360415477439119,1822468996195931855299094813328,28383230021857705644356376066195797849256575985815996276230659857038875282,2505811899652601329307633883795,2129479336930903436314551294613,27156904261108635736727,169105504106447939581393409990082429807929821206300225656267582020768909496362924691888794,22433835009961551108763,485475472811986302315115919874460345661316944949249082272837147292,296219591114641966700993182,302264663042668083249224351,3763492480381300654490329717408,2416677798529620899475105618594,28383014287976691809286902102844049006361520516515887095402370848193944230,31436566948994058132137,1792741509553738363145053379246,2297839180797813474023931681455,3179184781838457049551477840560,37635645818847963880113,12332715314162286802272137536871092,257527913670236370182445749,304671740017731697280588470,20689870358782586267987057160526519,3464772798604633007626813165116018984725422705154172789622526582889149,28383162633512583487088762386376486062808233876949843668780053689984260806,36749301304219057396423,307093872184388356607843016,15416453767772203485967539201743564,1372140142472927127099555590101713851030232,232514205631665086792141733422768501038351094319126559195298951622690891274969,224882635868999829040175834,307089591692989752648964827,92813561641212474171647025415601311647337517161186,307091952876231187471571684,4659337251689074555109026158792903002742168766483584031465,28383337896205996949264693366047290026649457199167574908606922318486084330,297422908529473087269968619,14686178065182070381041549926243052,31436548934595548846833,1904751845761965527285256516579316141370763153114480173419310773458008286925069042,137391547058271010463544919638302040475769088121599,6302340103543347453458482874183319601049601462276243495721,28383014287976691809286902102844049005696906518623429158950467318053772074,28383378327894657429825399520887153576020101587026277633331102753468881722,85080734143368687593267697174912047934,256314707179021970903440191,1604554069186609504699092343616,1904766323417269222861769293351799120920787923468135083897084126014427010018745154,1904770848313046972588282716613317613607677026374846479732264947228743600830323524,15603808667965713559461025175573390381453990859784015995087567901137093282460257393492,15603942077645262549044186396751270103681244106722660581403680047075963432141081975761,15603727120481248563445620163246076100816532729086367476625995335406188575136508156882,19879098861214357296182601432865747,241009936126061268405357548753943045902534162283580029619403229663884261345224831177924660353833660340587305125746022210922617830,19554471362787401563937948181896168,1047158350357696906027754323973680910144378421790571297631576339024370081083917742966746029035,1904769943687349806055505969964996502170340597229902696727840278347511227749407734,5709671392055145262606748402170314427034278904,28383081742146617040056363942629188046133111427432754087019791140879506425,1047158847984475330225108371936554923113117841153000236815842940302861002549795460562092465151]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11677900968344363161224613210933404465141952385054690112236027476927888037438810807226860588608569901543486662357352148712493424954229345462860350187682550795547503996664325307697192114337334347039430680915538221018318703886697735249448258102011871836205520126625414317456923868981872593827714804531949263576563224218966014848925585303274494116853667652580101811829122846719183575092379163896501910506933587619358245699092887178303415663997734761946933865216339606610699493244125611863524367274531643628612983897197999846793195349345745820059334796952443381505553973537826686066782916287321217382911230819868057164892276282965354754751831322472414254651709736057859551396544424381504643662715085018707018200074040862012115996699082792477510794338393255509853352567276468352439595722281818846942800356503115475620501076850089696210173139265921627907301032426496795810435826668834398028533354726167660365475467336634929794522395313392341027766555104206900335305770988300160787781598724097238834287473954523526308466481398569058213863053154741097062431750579861598949378302768882857168350942269835751264519836423537946784648910419796433070948116508536052798468943332377284689208830160378283010917462445901451575332638123701258131422372026817199403158855192844323260466328013286231662196061425615989072966972392185435649597336770400454067243406514582075097183925228528865520089371628139469949271566617209771226661652441163616789866148628298517481105885315334549497360632938026974501314289043235605070901961178350136613935894028246845356999777412582359523646112273524650323116179950261575478073783260955587737667906445800322624118210576558957749862829997374962338392320417105229000833060650900287493702326349950895482359970938056406637306436396845837868377029212340912267284381081081794076543403648074531777771405618677945089623288839703494698926419172893305391454604742755607277394491473332058275152411810011142293665289276319293769560502710558958548382361221938550666986624285904296019260402998730015429472335340385699941393116862992163023724342443069612221768326480934162734254519071318726702409002111488735122095537292511523606446101206539229834544470764189118571477472238407489490718914749252690550404759065507180495445579731422471732643053647907855149018514953959869635666165094722945731471951542907990625719993148607518191901090625812869674922114617577589269432337566451031850229496708992484967429664357552638325522895979128261548518131665801742382407684152791004173606017994481204650860446720059890132670501406539744769337568081409980061535290207301979643249808091684507929526661250364882115243548506360478794387535964052318562454774217160880798661065695308652307566886006061813949190236372596853190299477800932566435130663392647221883902274205373132896352183307528779176225101084869979546425577479340690482418369862664020943273846952132720415199081196946520749516505511192537446550978805048371191242371847357210354231790290839387569033467592795073918201786084847435706617675573742567009738763018282922852131779693728924408466581616675843807154010276028708061488853889043231895128647037443876060504113798643325393180737453481605981085806140115215800822600869214671839360119272505803735228637175574839549345344771107207597542130400717119819877661)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3464772798805500263157359804859592786311781255217197673061366318930950,28383081742146617040056363942763008852871911644105175654589282416539376801,4107749086650342568,2228535091960331296396007840942,1663987280330503904185997368548,634610324381861601887489918276230262791642444540583144,304674101200973132103195881,5909937419192921644430428883503548842360189005665307368683,634612517704840482051354287407678670542948369334967553,51628672048512486921844956771100016552010583579663173084421455,37487135018548069375313,252573928226992393678359785033706675539,36306507388855989280084,15173064852528383440886769256275297,15173054946590217608693901331045730,256317954652655673729916262,257528799204083280590970216,169491417979154200262267660034026970474,257528356446190115055902060,302259054529800367040470383,297423793973223808626892145,72450228210301701258760147431847206260,297422760919513692418055541,3464723425432413965564063338923808951684831316051008704181028663500150,30506011840789780536686226666986871,31436512846421143690621,422939871734483866290590569145717898171480603128183314533495774591,31731696813386354171264,37339507038185021808001,37339525052583531093378,27747164064665387048323,34831578539479455079812,259946208121448173377920389,461828407164722774384024966,259946060457416992473521543,295004613916182279050861960,3464734948986536067685217293045398713491033278643844907102934213238153,422944692891994420368910717708059212117589854329321235998602861962,28383081742150835448584966910155385516596014446724904159161556420782890379,1792746345404356514479412649356,10385831759876785952599403114962317,30994017786378045936772819428777359,85080896432375420562882314982115384720,1372160081785507831076795105509058462752145,232514205631665087997369792536360987030561185261758990519735250048352368106898,20642761731744133249681812742929972131138096494144515697274492382168453985126521707923,51628402257461566047317342808019729668778733131770916009581973,290160055173529937650687382,297428516934256595875503511,295005499630151183516179864,232515420339022123136596381053392747787040816656938092507768958652615756783002,2545513032424336043826134097307,28383418767817069372036064713165545356585119296170762558928036997154741662,279158488419985652420798283013593931172,28383405287841324580465194187768408898546924134757637757032116634994515384,1157164261262227044717052931793755384145899552543215377629666887555923164848668733830819913191,1904766323417269222861769293357787989388975994451442870195527486101366106896637417,141577467778671487960159474571076738540,76734430544409790058003468433990717315016251138179983305022958,34481066942532642360498755722124783,1047156360396884728241258596067954507159786955509219411752930226536537188399363304021663063541,2169089789344289188200529370614,2883653770565350401287343852681150066447617581840657993225236649882450212785199461736621709573961933618388489350841845946290231651037503960788706314150347670983159356530175]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 30725070096922533680186718442676845968195122231047508234392037631407634899498246449824884131691640478836308491902085721357012125085079648545576012934634659543483425290462688476366803680520377512568112371169208940947027957695863180061979416430301658908449922228472534750546400903735471083449948631186741579780374757491460349538196649529731890820128964921575259323776769655225725235398422730988560860168805958298807697595525009221393933648571631081716429637591845385335792312353009037296136335030015906004956329043160364977136473966926813011911983846613244981742858070981036537504133532166146160693527936055570421449719529672145810654982867069462357325596619075214948282379194292429281375189482273207457343096184319910006033638304349492755846010466413668157230144422772778559200028080321286274153489404119136936861389530354275492490229941140538422500322603863121274916784697461342125646517162567718634607563743835191681928955824245975589562233355976121088606900329639808256733132950397600665348556189866952653498673138930628211747622530167835154644004041726214542754857760249347515083693530337388257545931350725442898979262687194377510351265876745724779662743816339460112419320828468359305878543474658735900214143356141580899230066423282301964480013915258989537648759377214998231792784763132729725703494530135586651705929326451131931568209051415647077522029348871320388086428335492414315664029277966393766100288278447769734631685024168620752634706953469220270449312923113374827503513752812989080927343234868656718128947891533680773187266786751305287132319676071756988741340055303280191300665860713249256515149453614003985935997088186635303020309101853218319232845318512404899199759166969964758812305816054461546161377871631785776566389043580411699270908620217111117062130612097699834731305170249210659829762489615753836005517763213584546318338985543588943440517344294082248270464551667470740222403840539260247350905985589129428669136496233970528102756659822883827815408609539513508855654834748423507255098213941954657356745816870719955842443425399342641270293416667829929640716954574967119153344484015424575914762180241688840760466593778130285637028788698122450477506018853506109622712757297394557598220244048818945106982652180927898458108459542107053554101228537272058137508991946302220282567153433143495082530049602727489165567479060918814348433566449679348756884247995846924552907077470572757827514297051946494320971546648918189228111078089550660429402885652284717600317068283513783161788681740050172239294109769442953918420758282334540394701064835534815959914947383999122873175568617177952595414079485795349800883229237800515313082885531120350369529638464571042855025353723482579944851829495871276813227933988054226612544079606031267131667167097545265645395169213382798014583512358284720276993263182213890994991669311341316673741827868468803392628360111331939138451541892778554251593190261896431056437025926990472680633910507998826748599883474648131842315819716748105538790164997830481974399769927714633547583379032568518234637107678700711331647497193000)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28383216550114104395456358941419050251401051868749923232544318734350589616,264781763735840319162916619,2476107384224384177762053463867,276871759891869938404859765,3109852884902137712962876284790,168827209659172840849584784583012851577,6302295194155258715832959241290449870508300736006940696458,276871759909884330202275723,154206675261193696308501428277889605516,3525793483662492838916586086286,20447016290455841378974566117941136,295005647204103772118818705,295005056854223827994550163,35130341737965144285558032160432020,2971186666981141018193452113813,232514205631679897940120194455487192342570601022926257519838099723153283391382,276875449258699078823485335,259947093583189105867464600,210377887216865713497513888,3464748115433671422937232342458307932934725063760295403595926265044900,28383014287976490892952597016807894358251955273730800492994201274165403585,127827372031382133709808059620959948182488236191599712692419314909600957696745953133764555,210375526033624278674907084,207957674394395020325429197,7847317129634567697013962344515214402727215274780382896078,28383176101959952042769724101373125648501025906183382599662796084570136572,28383014287976490892916663439329684688418879814640823511904735227501748222,167498306201752251990204477859110199295]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 48692718818928826264307789559974757084365092896330124750888591207265925112594733510585878149199847536941241748914972783242090978504756838538284403654239023973227362888298832560379904247703847185179245313649380366116446463404663424022735404511329455688058368495662552913183290188478159321717519674390463545159134068896450595879963576073060940104377746054962965425149014169132191866099551088050760113735689702896960763044849645811398949848091682922206838620624418037597416812342171551447950429894770166547317284193661411975300096852844014862201297487709057201344876049698312950848812212774033637869677901386972920291730929201450967254955506962812860418011628666190086754224825407243469960187916997188088470939175750825340340200888781600519545527187609510535621415429515537660383616975495233646652441422757903454214625279571981022434772803600762636309790245362727875708186918917629223291715445524701184513924695213222244454182695217924676138256775954373615478046078386562270249720275927039743016156072338353700548951162729822883644546107341351077151627704047365510085104415160664261604163278343919383426502314541562823635768717263527528284465249147825394323885038554375073976519090898945578299448431089635722059940275119055464135072664192989655396997510017543044788497389829600851696932522390630318848149544376046399832480447895748640054029039899656754750759218835304196820169071734950718096300686287149172845055329407427575446377169193889809914671858094874990770284879064115459350613788448661689572682357947157902389807666883577761473070077437632691366486696668980822228857318669958976537317342583625409183950661087866824603908600261591126777591786592745589966541086347017966330936778389652898732092926517670201649868941093593893498520100833340801851084335724579300922005680874523732075162625260019859342492877614317526031462728784134041119346469150598243062615643771580670844615377692878727417990953485800264653880361805946452130826895471939400990482961668277068753116110447566024352301167477766830716904631599288172903869131625316436502131007129974788370418455791593831228971827294458943428910960356531651751299382724099750476441973253726746804050195134739728187122106195877914767360133380327731841780786219655194242981382109212276178750966715233733502732919822803917441012589064014792163634687047232931100768218610819454459944892123034723870204033205490343531595018302257496165687391920759410390542990347773292451454752454759669685704097630472933840655253802173371023653552613048146769981508205586666607569254580263203897482236330786097256171055731120601270340715652561442759060619732902993527079660248999686335484906309218861986095456792423140943276924144329128531327257423550471751421817230932073260956597383389183816481410858398780283185674807234392921650712555708118689721526783476904560630233309808924958889553462657793398683512791426345410354235074233288937683863866997)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [222469359995307095705198654,2297839181240535336194228265107,30911660040108546434440618560200853,35130401237668093882621646827692182,11240904170040872927755462138354692151061553311,1742346751646820322385581551928058449928437,51628696568441140776066681199812784538172848333444164061405485,307098446130153936842039601,252573928226992393530623672071119348019,163514354633383330987262670050824364341,275656339322847180016230710,275659881476132656893436223,273244834823031467629715868,28383378301559955697094105280374997308327631812086407930167702849971986906,167498306201748623884525999875978076635,1822459324789465032247671529969,51628402230519879400027376860375732155739099945104548106772978,232515420339058324638591958651067725994546272144183225809163752381973246419444,232515420339058324638591958651067725994547600804073448446913650796572311462389,1852180768130816098759598711288,422939871268605220405769450552222772422464758341509281850978116089,3464723425432413968557949978246715451584445200936072630810511640797695]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17845753600567943609891191265971968789424615908491693878815555140405103796783973872587215679262668554326955582212780137387473773215224748938004818599243671236357992321720596866166810269995243129994936595356235239540981271937536799162414819281217332985543557670318466322194890760432435393021804969327661759604888811186169962837532534676721869031072263962068219139828302921942041802569994547468127478961295455255982645819703328877141177483203656732548007092096435423227220795373449280944827285427837543140561784190940611491604153003185551128723405568833530720013184273022146216505703937495914502824141865683801204402122185184471149164502313492583316582926547651444875631720355083640256853905682721427312840365791466494531295379511341257804897714773912286671143513390772599238789261228456267637794984265316800241506151162323238856642585478172303117523300214873691114149643701107129138035378984796629599421400260637235863345120265229695246502559283315135026475044704847575051601819255935672756462235224281034381233354496830732633047314887095056919353637051427999182813380837300321637514903597642182613759386825649416003189401001626296128574568935184085531388620962714346891764494125884654902288082913595100072607067930837865290663252021651179057326911647022148887958034962637983558804872466850887088419901521142682418643375093308623820103633037823173798776604458168753872288022657108875002220590854555194254626646594800523716183291238764491436840828415062385147792231272938890095700974084075693278566943610709902605474321580490262121821271802404546896168763028639638873076174196734470617509165716663075080049305994317800398564214128189145647631260404472374466279568470758517259102747115773731940487051847306914999475904569363633237708425247029859377335980106796919029593881575792450400090054550053857571424063274775056870483017874249286841117067842951305885545601052586514508834706694454760097409777767894147163660161981742220191656496329089166074677647774079818762156307280318071221116649930799777837397920564555335335984060772954532295394867039675934914419525340051707363144473533942676405549418494266446417791527968236406792498275110610135424961970040048219829883266540116887472162783915391456501051407299043857726416893395568622392007686484359523084538386884247865608520218321697011769294306113337457478316776760927979573296727005061519514840668339760083934995163747650082184227544990208437028408155209543196055675718143935639724130870156710717699717175408655346304474126909830775972277647465462034687655849317661436270434692845190870264388917985675637211936633943946196190592566291084235449591765179751846746126107084250340308794261883569658462241965325116135336117183598954833594023373946425503969599640783404198456674808576542530900678281071046719397776502536909608960964906625168088438433637142239444112885247802469966812680403996573756715412514588336152106076023644241793485831664005169772396534123463520)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [19797731541939723078021076520542721,257528946796050267701944835,1904751845761871162529982930083743676992995816117957408050321384726085776510689797,290164630128293160446370312,257528356446190116398080521,167502525002367305317672434099403530994,305894243776030252389769972,1904751845761871162529982930083743676992995816117957408050321384726085778389803765,473909547334149812540023544,224884997052241263862784806,328834907061401578908132140,422939871072418852045158075706738425145496203757331137291444822850,2387028896198043255503705383792,24794603951025572062065,24794603920237097362290,210377887216865713497514867,769323143817780604958942187693408949866885509360296840,307093872112330767941444491,2416750341605069359301768160140,261154690966963866065609613,290168910637725959495099279,37339579102378276299665,2505880809309907299473466860438,2387020428994507089476137132951,19797929608717460338546900405560219,2387025266911773189790659453852,304684726615631593969066909,304682957223349409549296543,114733454310287781233566183637665365503833002550178,23319422840687685444516,1399410587604342744880609771374196800922535,31731822944967077962665,379619974628471217819820970,19797969280834093634738913020617643,20852842742269378079185032979948461,2357267558304716979222925648815,279289906697023172663288753,4288337944261762636881930429362,3109856503562993133414639051700,83086648750900355681845256570205643702,212686621728792912561844270723289228217,310731571052487992084407226,10973262587139491819096032550400008889999762363,310730685608772454025929660,18824057038719933631408865756586941,15603845721434269460200348302279107644277875448101099005651962811368022144506194207690,232513653424592034081828454660857379608616480862438362926641036328084263838670,28383230021853286368575234611792056811983778544193424771031175182586651599,3464723423825279761875842497265926680268185991820133314481004898853862,310731275904582812731581419,28383230021853286344049318551372724982973453686893035907893251417645687789,1904778086533641755575565502916010801068055665490088870159384621250672275017868278,1904766323417269222861769293357787624147387465141037660576455886804577465301640191]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 552980907200399767897637240904920664587148699321790253688394962254651711987965657930278121534158484989063236499902754620458623993450136488136983253138725250741681759464333173134361366944960045011863545831645238920840582091100275058888736049753180443201576535583611686260779680134261283273414099978561219543143282709246776347363490471267157089514955499157395635038978656126977620011028214247617420657669549252788253562188254034756988095537251407798289724270156860672614020586292870391858641724226804016240771830911956472677076894028605422087081382136318029472274286533040346046286651283321088402728368814235024115221613999414938906892699004141814543309503307797383176291420665490127267054294472436463444843701923042064245390061250584662282912866777764893864512688092773789129648704173182504962873310212605079021216807399520992388848108515346846884928089328079342585193646083947158623801673474774483428535815931604236339418247826207407926647028481873648677126226272349705737791567024686406967130473325951816636314559035402270653326475956855883374880756116530618195625591222726714432984678411129790943948305319721542798733430905704790855347075390329909953306676390775366008869828837150405308659564586602260104574332253868523535547418337207594533892379131545404555124288273393897372432157579936717467965631637428231156099954797990744287849637888816102816013963432186295844986157678854389654074027317396343960815753245388635335611462111353651885831295062555628320160194810481068917190388989102711281688268295169210002711632265787186177590123619971349019351749216834058207750987484415795346534360221500814829795568663466217055892684953749830010707497528514384336816154034131903549088399488665343108098431598291582696499966177967379360061953098849138902583290412391408355714899198626166286177614906704283499465026062602353281306271625682247259470172327854363328649986109638036503355414431765376109318700874503515774303235868423537440190751946261635715981096327485151788669912614825795846947052836375652831047194778389521805336894394619671017095864212327928359053988370980820796952889811460577386382528938227194649731488853631181216115284792014248383086948880542669883251355097147055313572943333958034914011500638300321758438809295190144176338381893805157656448544299613681253968676455789341325287322734350361794990407887670696139287439011975939298017175317656376874288773260859363365765679412544562108816655019288071697223247660068611111216582258127976064616956657751173250722121406536027086092553960441948424708127965619434553809079357657133079545465719085583664392137932362392468201334837441435173383166851401781339007144729467151924566557364517827753750391827710154700984442389003996130376646679563514354019469258067297818316562781276035438172978957501879816803204674993274062168242541933546475858528291388368987823915159242738331899130255845221049350787561277949607413929558283449191151278451109989773120174462653566267943745899048796910502224483964070237500167188847164814363613226159268952756202050977677485620846657268898790206863983809628572935193841468626438541590867777998592702036)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [8578239702806427438239478491672071699978173347362548930891700696392889327567507021342381191668816,6302295194155258715832294383557008070483400838575326930002,257527913670269359289574483,226096285172231957805474901,1047155863498681245565996102404685894445740192678316190223179524649834923987397731813383349340,379621450331966111025308768,1307904922539311049772573878490719636528373875802801261555621936926233074682442337583316018288,226096285136198762739934323,51628770128227102517148747647019488858724467779777832638391554,6302379014562939751417775749508065818111177140627466790150,3109858921119466405711731139848,276871021986040802896422155,232515420339058324638591958651067726027216701870477218313206968820612480279829,3464749758527012493170082429472136824419907274849529563299977414747420,11330118039870736900258375333520554983353328938,257528208872237526721668550,769323143817780604958698452144066861418891603859449308,252563705030938630862013134181615642077,6302295194155258715823654401584406117309526092683504690654,6302379014562939751417775749508065818111177140627466790367,277154422952923298767151708064971564514,24502240263407897550874485151180259,422943688359458553680995721038155552862893309332507651288054277604,51628402230519879400043710413420099057725295387905316956841449,2832502324618123503888059147756,3464749758527012493170082607878098410068417095198305414898705568278015]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 503303538883745040915181455830372916889738814613465438201031979618378826146347958027544861491114240586621124904036103283967495378914121092552665881153425822012833691881829845562718707951984127025183913412491064238190188780230066974370626479794202533445695744081589697011137673788106233668223167449638866927361626794058012034800270847440963878123894764100190242591795100333087463208381409943105901979933147627205518647331470324823298268992339857848203515888841727670886829658696987646393107231887305568945041391295604461705931744424052291949616081056421947582124183849671778809925274243194139739337444288656007918355174486592072168145305281226507912067150369805821266770271150732239578412789609348964942854028638512711412630800032154386704539911731508764804663368857636154135355332631401960872339632766216426778949054434538505115790324950373044867717382759307479164550367130926313232517702589838847448958039027551745516215282910651187603723449330671266020318258820102214854086059721192158427243707717719036394730814312742376934661315440430275421555524886808132203842354904615511066513750035587755203063569243806200170455033541442659997320046845504244973954374260531053466930810130337030069076966176102034782345979557854121658801708000548687094434078098111774939843075579535356647394673933827255281366667860041949033161660052184288527017964264304575030720324929502920101042311880636802690561056751379229511726589462470633249497311902758037876978833254694131790505076000857257851221031570499656606692510549189647657493736140562940784231482471266775825037705688597913963304079372043781318115243353739938471363058279506474149212965199332528260862052710126841293445611768740597792394388095960515063090547489065109568519145971147629826618063409369996079422336867026358107653284499755938316320291451554685573581872914417768774478128477860363853233222821807267284570968183420784480352574293199581495302079851712831018443883325236022007344159170114692478171290268518504847396209102463856640888295174881977737287796048885081181144994047576408047408125815908029471181812205629646942923217114712722595152533525523536923276839486371076364722988956930069624446923219700973285341334924631483017958215249357909363960208177873892157479850900768199528469069943447507730915914708149619287946493951434232518319789388057065680326908756887485025436032551489240518146687800242904403699546584417713313000933596753628502652454148011135508774721285911721163263392962082974684744886069495379188293917855921900173733215949659572708378136716313133438555304063189870080309916019229629953319327104524540692649427735383144223484076549154113179827744053432457348573018107147032880378635410837055522138432456240394791833413010330826569307633154368484409117014632621734761575282423961901820880193270846736945976416547240030542152028393915821734400553468927937629387594817395811748691970205527956042116913835541545952)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769323143817780604958698452144068927598354048696100660,51628500409011909942292815319077257028376438217659345926006581,51628402230522071920223000641611452353110435204745430114936630,51628402230519879400081828020852412632289962365914409822234423,51628402230519879400060043965977509854970924644903858276837176,304677644146914148392281913,34535655960183509002042,28383162621986618467449831152861154088552440211403577056882062062221436731,51628402230519879400060048620141476785712433487231716376356668,422939871072418852045470335151478101895499592013344500259943786301,422943085757691954732676121379876671739683518081965739091635906366,422943085757691954732676121383864355727038265700677160272476940095,422943086052029880744333808316919495002459532071304104968062936896,422943086052059819605374531863198897486257725128961756746205800257,51629088887299602711234266976268596755689378303156901326530370,422939871072430825398169440908895839872182295032079009487480858435,422939871072430825398169419125507444948980969884488905613193946948,422939871072418852045559538127618709458242310231046332159909340997,422939871072418852045737976760967693783290513116578594047763851078,422939871391204863675040488430193702397060601649042435774652262215,422939871072418852044890406871335517058193744502760383884758525768,422939871072418852045470335146823937928568850504502172401844266825,232513653047103413394773306894988777081876297081509792783981469940208116049738,646734919429464494446302899765080695149625062437761151680200714059,640152901200179670277683023034851293129694118975226832226806277964,659898955888034142783542653225539499189486949362829790586989586253,666480974117318966952162529955768901209417892825364110040384022350,673062992346603791120782406685998303229348836287898429493778458447,290166991149301650295269200,25560142365190509960446700694748670806205914009936858212828794319402620810446384998225,24793595078733511173970,28383230039960465314715465149269423613265361330855795217562361274372630355,232513653047103413394773306894988955509615956241448283620960474053343141341012,422939871072418852045291880161311662471624344222097796153677358933,422940675350625566247262797543714734538394156330776205904959154006,1372160081785507831076795105491464125589336,3464756340545241792962220692619411388398429898463874807668963328042841,3464771150086257668848630265654652797659300014433287749691734607439706,232513653047103413394773306894988955373489051524322908833899460774841972565851,232513653047103413394773306894988955509620609594307012820180743916522484442972,673062992346603791120782406685998303427428914718310223630658348893,51629088887299602443614426918177676424476757169192854849759070,3464771150086257668848630265654639504973604784698002552164519611639647,3464754695040684468761927058168534166624148797663223366630176640116576,5500252059969802936964115968028188287963628427247261139276264777885537,422939871587364294367465238740657883837931747666528750781835683682,11240904170040872927755461695542744796490016611,1904778083551332394370086145375141134591520528651694391434690126395041245800867684,232513653047103413394773306894989178604196179919319769430050490948094180370277,1904751845761871162529982930083743676992995816117957408058784160863519131696244582,10973262587139491819096032550291913697477961576,3464723423825353324655690431596082696989762834017791452593115672520553,3464731657977396905344844593524827333568819695904883015832094456588171,3109777922941762106782305298386,295009336624980509334480853,422945697032013875591873762722765182838157127784281208903745579002,232516856158436050964019436110701952373539739070897150075903783863375874664447]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 158140807230226973664605598505230424478281453216184656292651391436028678334354982158534295036138666732075367232483402000339226804604224674118007437806818141783772509079779777022470610376697768087065179319604103139855731441436764422229966446469582756659368897328667939531809332829349642340398356950351277575563377628428213386877255129744566989792221960352652941665137080709705095438563240604660546949510525038553486456486774509090025795991797714402230354632999050704161360610110661155143167548966100912108037095657279396526664510189157372429027865361197494010317569471900737546345809616851767222726023490108866329509179761586015351035834861056242741533443508199488185638757588110850271448086869786687488275128906147337578359092270361490014949544906145969171475621199919402830446472820927026575191469709715090699276827938844035182653852131040547481313123498465230099477200451892584161844142361880625669989890026550978166586072151034856763557734649565095902570115218194263966163510578280338151040640821284010662179609251209833374074729077403224517829269411729910430673354172825001838725089601157245015653725797566166603269646839865035866974498143740424138146146675708370441582598689170274541821793516237921334123225062940528742040865945589966980706910926535595871378785810262367052145590786687112878005905821877063898960801811473630772300233701927869778128776539477581031908148364734271230947964024299155552683650663748740141550398644380715726151522226971676574938376909974039894161729444932973448826447297123052302128977821704004335508574512619855856227128896559045382484979242560848590285471614933698645426998584564877275501749162040613270991849917402586886004868679900323754754381173759927840654906710789518727986345698686888989849838275429487379847465442221823044705422657685995171207056319355291953299274591223400092927429227848293982632364068723850651497601954574300330919197981360733453379797896002512018978196625249129315317445087353484920955596608777868790478753661699997527528268431644391791858116567122447870609743175576857912708727982223582904619059293525467748075379513224375835530950431306814686491500639796078158790649348523185092707558255022147081958343874920999473808489716303451439583307776302039142474114468396962401791832162018685633782006764941662931091678768551318061261629652226224686309282356601909010117956717222755660022606754062151898590844070185205250821894304306027269406812645032347352078190645317639685491418143949303012967793537889494763512284409223738482845696533633817825719945821177343195814580757242196011723079180678510102570744758986740380165881600094924009297141839829435371212449939458663502138484721389855882157957115338706409552103291767443293675181640656495269493486421661873335594866495470918087574198385731209663540191984067689804227517944564486499180496081516148854532941612931385284248705053758699949061630114580976286936017812938973415966462896019029525781449730359010466870230143836855702097068697818803670489819048229664461663625710169242802557890518815214729654608932835032748041926954543858056885069176614534816975497352334849945516426993894917968399609607858099831602728)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [51629113407228256297836152676118796733173477512729639758243963,28383014287976490892916663439329684702376990823917936392128442748408834172,232513653047103413394773306894988955509614627013452498705235324373648253298813,671417487789282585078627437503440953130450331402250232647914530942,646734919429464494446302899765080695555709293417746534697685395584,3120134566063294672906091393401937354273182862541120387292485215230984660168812673,646734919429464494446302899767739881773465323831258692205744662658,28383014287976490892916663439329706483106361768846319370758983111946971267,28383014287976490892916663439329706483107984549797215282637392103344875652,28383014287976490892916663439329733716332541494050334453674728233225857158,232513653047103413394773306894988241809537712602467106221366034450019602540679,1279386418870628244564815638848050623177468172956554378078302597569574317315203090570600589448,1047148401221487724394467589315438439938741863691717398781850420034447657883005187698436221066,159656362614661993380441147276699174380905013556248428328771454009849906554647056837388428,25680894312502955255950,30830530399284500837718460707809423,287758586387105632583100560,83086567492464192736482694372107757714,310727143599617568053799060,162184639830034396645680959728705972374,232513763919898891995143033231438416574414596878119835062709309041471646509207,232515420514316078525275210368828546768553933746179141017879042229951634778267,297422908529495077502527645,232514426487548184090182931337514123181908225033245100607361574249804787001503,3464738239995748789811917019761792452384802780283395731658145740531874,297431321127621364546644132,2436561008569273250905637693606,3464723423825353321661803881438022101706348540499683369115536101124270,33797732176031713470639,31436548934596890372273,379611415068972046080714930,291380788206617160766236852,140913421747689606190331174419957950652,3464769504581700365602251694682790858621807362649158453059651583781158,422943085953950169417295605376517906255100375190207253671488432540,28383230021857705644356376066195797849256575985836548015164108553008884125,51628402230519879400043710413420099057725295135686144295872999,141255402949047372085647576286858220806105402612205720492624415356500384189174461957286378,3464731657977078146274536785710681201945570735624095385436050554792429,3783299521305122719464814520815,422939871072418852045470335146824992722817851116974111412737452528,422939871587364294732885260460792839111809841502820034388620650996,28383162628575266125420657513350599584973507242506713805071738506102876664,51628524928948602813805107430379633340393582454610493011044859,24795018251400669211133,51628500409011909942292815319077504627271563790143888454232575]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 27195820841714186819791402946218812847618941356215777047578803652367493039298888589432595431833894522433008517632081325887816317721824628750214482413038087186367012202764644745079742688929187333357262828015723674605117983325719271266949254307611266025268888992277100001536339824140054180063212384172184548997031844288520468097017948613133414925356672333308247281557192739725714139274775439100706848043558792373872270995089932387093216224806366061000982643207458362902053239469836970520008149824406817785164064374987274838864762304552544456305775512951292477940456856589258414521439026101667385930812558881493613857346701396378765635399219379811333574778045724743089940903846370459721578390693091918331185368408501783572430155221575497805768040615380014039783128704245827133858715504146522521804007641495719444437112263460896351278337135935139235231829041779242545495825678326775007816290011448522029277141096791047220101298005316191396154526436095017379661871604659810815962747293865934392568746988950681533868418792999560303006382565728321524684294148875048978477183935589164699323017731471479915726153143414964659892550124888022976309776740375663268547085292229819623685962507902392445444449785883068693750951279218316440395694295519729382580409266703262884622786829810862793987165301117575385498649020679112600483058310037350712060514950241103627723072284707105395374389703629590044581703701188741787459833485660993332281002379875685717367986845759355717736688978568397226178723956389474640019143555656983104080855357346226412949158426012060761890773676863793891082002453519849085485105569703227262299426262771876763962860588020098178354368833700489998665173413333624898697828986573200513138331093294823773232738069443403837386199291420565668992869375496311597108650087574916741223655934114383850001894081621756246403586726491114627397048039856531952193607414939849572517770090262881729961697964656736047836922842614159208806773546118976398638404469600050588641744368049675802207542016193199482437365358763651221066016448473488319005160262461824888448266266108992365118915209108307316389095944613594779611262174733695204928920409791851168786945023069081045169799603545134671186713382003433234103862017004047214831000983437257094017927944878413439646136772726979319940355389536845082801850621549754484104558739526253792215128212185400376614217212148774245199726361756693069050389283390176832057959118957182205493538795142722752459360451965134666283198184724846972949138255932774253425061866599152901850882116862049406407528764577680049744060216150832755083532955538046154732127672126737736828294979446509707527827290652755896678992548364619605729428256419543214221253643843711438729658872465458272577976212148056436705183344062719094144600437914901137998574502333928214596799068196268882856602181462947648839110381214948221194573026111930885705829558588383951320677942809067924518943981428813679300555321854988789110384455761572589338469675478387460779285793006043322544731549114344)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [51628402230519879400081828020852660231185087938398952350460416,6302361055631177090207885445797624089952086560806963948034,51628623008664679910735334855752559777299796518120860741970437,51628402230519879400060043967032195154360811506949115343710727,3464754695040684471754716946744570291649307206717964817079201375889931,422939871611908170091022536650103273457560043723047364102686943756,212686865177129276496447943445840833038,3464754695040684471755082411422226666175552203291607388972118103206417,310731275958742556494408210,422943086052029885494214129642353979164435238399223918849843702293,310731275904538832265816602,1279386418870628244564815638848050623177468174052680606076479786222337941852415355312549997083,297428516934256602317958000,6302295194155258715821660235072175085073443598933036903290,3464749758527012493170082741742464617582167729540704169386927354456955,28383230021853286368575234612104283583634786250621917494992824612175129468,28383270488107988827269214739153885298793254410635886452954006104205863810,28383391807867991005154277051428316941231698159393820584214608415613168525,3464749758527012493170082741742459300426775831323660342280415028882318,1904766323417269222861769293357787989388975989134044049788537104030452126753663888,3464723423825328801733150339524752380456319521986908796961308084710293,28383270488107988827266220852514578730499508692935219471026422046052494231,1904777181024278417133592358317532936502243286957966492421095245151616190802471839,1904751845761884645799348699261886520303125312890942019059880822051453801285462947,3464749760134882420442502416573314848862082581265683339830508376730532,127826886275198181690516565006877171701333684702482971032244482659215015050294642122599353,422945496164758345410431115077570552223849903399318595855262329810,1904777180582499196770075258830264588959490559546501244068759830073956463662771162,1307904922539311049772573878479198091299392691253012457057821709194752301570467651164607818726,1904751845761952047311922941253429939127384516314287414581179917543327186966981609,422945496164758345410431115069592344622659372050386475024586288126,28383014287976490892916663439329483235940344789656219649228653297943063551]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 935496109088513956606394097514709965698719407771986521462997247201917232160840197547440244206763825362860184830396200925255015433643894610430548294300983844798471492119749895654778717550747601718877784299722598330156307140040645754686931561719914683190181085753185982508958847281738035190593808481145456454738303983182196919971877088741907654074834870059471669665656961157179907168591966739954036728266972192807739937496394753183165758964045000962765135374162897138872929358380470040602748536856964788189940018149728100323184329184583081992100976539243364843175818049112752491674489300990031698197167181005213940104413445781236691402867817004872732633067148873811712755392532270028426365886438872508541169549595343484275369039381209744112360301936038442736834906190072344041859055508272579142270838790057614427911511768628042425327749413933475161008255877116487112625488614447398406903299541231222508966246907975380782367755979663286262858196652540231460298998711298749803455362864078084208644935866222233505854664918215545155932606863008355151417146514683839555623082191840705087581788774195177512452529673062136779241048360022413894242890052000332503503363476303621177340906083864650115000150563164255261969009954115790525734573250543553197834628416287343094382050141231965822936224105156008362198701209915084668144437167609410576154727709303238380303753400290569539993006538054432981503975552151791196336349333356712969649458315549756540472108094750125398356881508223905857670578970438078424284919850676729404098700358011908062817767268211124401673505664024994618098335999234325719332378654913779448629058695831506932353095515046039951518096560565207580737205093048767216790413540073109264405689799850811564205619617155771557912157121184212849119126518375330926129278052449509622327389748053409538245423305167064501896401078380907648840819558609550124998820825822269546290448147794036249356509838920916805305158444670030739234134755171890531394566732791758921691335143751743181070249951673792234212315627616252523735110431928922566193737737795780019534094694356085405390183508995014957371439077451046825971687857447845242582077043529264418552630591683393430281112691548873083596277506787452629106299557270280077656058755110481184651191184248222047993095675643277156833867218243243306712446913667170919478933891269836577335316254517324348479903914721889890276335549841212945820709177258059431018499411359170062109754920412352046718718279295263547118907545669847255143838093464880118579061317015395184850050558153601180855963555838909209892061870360981104306321898515259319442200902440742514712232613400178938594599273798345620049715065152600236481957262463006244722463548448203169089152731294167693332804120652245804585519601171012725683983487468065103759320128036253632346358814427195659854003231678330863761408494133695140935497800593279935390811048945602)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [272037975092747905303882836,307104349664727064778845274,422943688359458553680995721038155553179816846658061431224933461084,422943085953950169417295605376517906255064106086606547165685656669,297423793991242603572079711,422939871587364292905874294974481074092180138285776256303612472418,28383297421719954392297287089094411336407740004991945659078226694707784803,2693845784153945568554172951653,2832481768008691151386056272999,769328625920818780939756041821664987767585671518006559,3464723428043688287484922938125576038429395252307807389710862257138976,422943688359458553315620311696789597950454904159517063115233471779,3464730012473011286498565018126782663335887452012793243890729096228144,769333375801140106374240203797371315687399553298771252,6302382007718293005106952230704131709898713036535983156533,51628598500711204562126800152458445988934785039413323970293048,1154342807912192441409957266744639457504573,422940675350625568074273692246640584190960515029403665389644066113,28383297428308601780477055220219806322465571470328464644652990471080947020,473915451301185078440504653,28383014287976490892916663439329706487096074234874937904031790755576982862,3763492480381408793662777601360,310727142518753657482915153,35049261689694742664409618054458708,28383162633512583487085761557782824463214942190786780103640313552561941850,127825732570982388231746531898857231440828951458647168646312098015124078778937424256871784,28383230033378447085418668359236532126329710206221581537804237265565560170,2387028893689268060276178300268,10385851615280202795499763614625134,23319278725499609591151,1267801728500530117955602394480,422939871759066653033740165004487277349140682033370836124285447539,3464741531808504156716913113482156794864168907098035053860085925064054,28383014301142335377549292031561697285625742641529338150953622124876443001,28383027822253282812336560570741558481571426624160866721746406245583990138,422939871072418852045158075711391128917584766745865531742328106363,6302295194155258715821660235072175085073443598933305503100,769334106551958771825699305639787673828909381265042813,28383378308148602741979907577525788212715006056167888142975458117931675006,28383378308148602741979907212061110564980705192495552122889482858428018047,2104869528072662891556768428348004920984916481983698839301646982256607746515840392,2387028893541549979299991530889,28383230021853286344049317820354264702715247008265536444636294447010590091,3464723423825255235959050301177672683276985350626883097289768183967188,3464723423825255235955031171675012700251925217336913318985714369474010,28383230021853286344049315262503391921649834068965413991156588984667123166,3464723423825255235952473454574035718798166110244302770794420715302382,127827493559345586958336437990933796275119258397321275318234069128759916076201732180192767]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 109889384270345876644906472857944393683071961896981082940312563561897782549670120386863958307142251430800356326687860717583379615912449281260246950272356446344472309624312021773569121108549539721062764690456528021243708134795036198098432461260195797640591876247058055105590315551521004913374207160251442424264867307574469443131209043209797476449114878211095035782163599446520431955758605104336383582897285390259977258695240788233100487494891455201058635876206195827393563932447205324392526474620878420829371920089733118556944053720861071425586932947861548266244723541401283237675296690636624675520551695402808589753789822189204618255775019900625765344785443459775036589886561693136931805175858016611225658990191223725286096458979508646263930597314047042570335092263394818144234437101298684827610349938649678572980712884925921135319645643787595844529639409181827177720059472291716467500545369285439197767017832718605487955789978526492292275245483189672030374292280051803785082044875739916826216499947548362678578466080660956836976783530010517097729454214954019719428725905737297049344727722623230740512250829139515365724840076241610646644503692124328689776459400601568454874180514155860593965982688813475986119720317959035878048490606519386658160154233270126686018730760464272479742013276200957644825922726152648806606838114009781016226995493346147242915108287852180165782885531622856382936515276301943335852758592530122412082235253744192705910708946078057211065638040085651650395878058481433056225061361230329068853507973050461916718632926637777915671721079421638841956914316926116493576691519413248363194331605740898013349773795521757195368130089178103435851149338494897591964819784676790577313444239139798351381137436299390251036296890168968302123776801321357599889895781428898533101888225884466458798751884400390083588766509601845038301345760629001723597314171302682758697594708971555445147781387186302292620249107522215250219999220764526258319429301443585932726196407437336695837573904703120984183876320101290667541819749030888993778767688014263008899261644214887647233892430546964392011595352490549071447688189167127124248821101484530692440799742472240187280742345659050944233711696517061708191388844238760150133761168093599804472626611637332675053267566860150808186391431704503822920888423164052105676310174739703210169100392270220673472457166130925508753507329058395930430905899218540270512358293294659161500431020733000616647098375884564014334068092743610227490113631602354014031328328987917608617036447731964441679610369221251564544454984683722174084444302331685276304178264343521049550337312553137383081900148373101957947041226709233917718194147881740248306045419526575114442077399212288801330766882197523755775704063930048181742724335417735115466888351426129181434691961623555284499541598061600701313359226325915943532016930950203985942821835569521958599222519179032181205542621377019067520389595658290870103987962406876066496872166897226191423044784305760881766483617193280527597660368115737428286)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [28383014287976490892916663439329483235940344888703513231135101263290707659,51628402230519879400125386822274284325445020123279796713991885,769334106551958771825699305639787673828909381265043150,51628745626269438393964580907222123323909947777054487322996431,51628402230519879400125390811013303613680794099652769080061648,6302295200367042098797222604827974579523855354551327436497,422939871072418852045470286144170233083398527117823656850619281106,3464723425633281224090323762689464036197000728945115677965428798172883,51628696568450640938133649299581709077165337381459554921787094,422939871072418852045782567357676472482496801046915736414689603288,3464754695040684459782095533729813585724473458211048747573259455606489,51628598488734564019609383463508799706033024764087870763740891,28383270461773287070009007263115225431889967165800995389351537074001325788,3464734948985996605309589674132298644968333838762121768824158456557277,4278474325141597772667568860896,3464734948985996623268521793621764602788977653158857008049603656724202,135287524030582447914827417116098514583423062672511992580842800945922000819656481921445625,6302295194155392531198502834746920237049109323727980375842,28383297428308601780477055220219855325119682141965113990331174115508924201,310727586555662517706829612,499305107032317927720136496,33832327020620519869034866661994289,51628402230519879400043710413988174886472884719274053612777267,422939871072430825398169440907566612193320916484728982364079697719,28383297421721561379399362684662596548760941686770017690475039279046111032,3464725075958652687052802804045599735400197543623685424313846721326906,769323143817780604958698501672555701330532166555053883,6302295194155258715821657719964195729629093856931113512764,336095398351193232072322877,232515972573145633902765128500988080945097789356479810780861024598198760419134,3464756340545241777994251317017703785308626525148364552019684914802498,310727586555655921979633478,3464754696045829981894335357570057398984234515457629541976930597646157,23041411575373391781799358620020560,422945697032013878515100191857151921832625188187181745604899286866,51628402308345207186445427010249005536718128222216880365940563,6302295194155258715833623611770681320539028003580556521300,51628402317324673246206494539692445148926971094982929909985111,6302295194155258715821660235072175085073443598934110809944,6302295194155258715821659586035067768219990032622069657433,51628402230520975615578135225005515075401431417056479553695579,769323143817780604958698452144066861418891604128608092,51628500409011909942292821966272267886443958001646438852767586,422939871072433818553522661920995237603133019595508832123436838760,51628402230519879400114497121918816402156255719978244273778648,28383014287977093568323883642118346438900717437798224497949466530103078889,183777977410481719419088874,51628402230519879400125390809958271680192638870740771837751275,28383014324179399032923610812234324929390789477758014736243867648579776493,28383014324179399008397693654975086798706426918485420798742184100207964156,1904763610313618166389231967879584962870998344227931266702225910712138630972747775]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5090497008464832866878769639505987747126028720651041745573262735619744678362528870035725223732027085596461359157892616983299801858693466465241859130830147263251006379667125560623448340781714021178858547049033234483148344098610958725062365410109990990400669557591475911179525203707458006379400355969740423294809724266102261209214467154910218346851999750998808247514576694430447291466800745238804430680033802037484950377311476101773427804219566479387301355415595045095125524847239545597880685447941835119196853327986245002138405202485183225973704626041171470891257592655593394434749872629295940961987422602281086558158050432567350349325423714995431636117587656641473687534460033471069490957139360344095304586244520632661895490555571426820969789831898211321493576546575299024117516168867676868150250667131435961246305050589978508035043660759983885847721505587537315215566231797772912405990522566355100875195993079242521605777964924848412959166166021442663957556599308224473410549534474581839928971932712002000938988372787064990211511642988575484457750724556052991166022643548809464084758280008175935643064048436135854903416805660381400269666569054682510521713306221195020980926668044014369782706151071523648093012889951351014446575125864551541704873566327788964073844060663039950633773124809370569780051483921647905832224816294339587392324438532781610347853356207943829536234480597673825266214616486469380588236366183458942108369964215096075683037159188379608098231203905328731921692215874546673857018752699512261181154168430359073272111768985303963264929137406285571085971916249518608763002031412993603900879948131209956853596972802111556696199372613329657093660809000567817518087560151130625688392711992035513666898395729186306339784469476987831845768554823043345388437190704332708682556575833274694453291471363006239900533890858955469596712804505224696521435074230343475642134992226301872720644838549935974135177952935258304405413170354131142698277655674595017400280653139595706192601896524944231886671742924524274867930355211010466904451751886885516138980289937426635037183449723147702504511699286329808433478462460555046088161027159402698408037634249725476338537553639071824991210210801094591060755451722991934231962623254037551381530190632584186189108024083936225032850723709657422101925933911678675478073087667703770629941431511090403284187116518909024445656832200303781756242083414007748962000371585743787208597902191925599093761390421587267513111146260140118723845949671542662274953806415957178124476571025692472746285221143328795084724102022104752683048023943828737323056288504252773405713048429818633178546431350662103675323920832118098020156308909097491378667729139264648195621100319447233768603214172972719970843239845677905469115459174843126768861164497812491631393795284487939879332029639662044646937704867978443157558148616557466857909757756452429300706010149312972270699919110700455508260320005619871391543558982273245147489529554279411923233775733150987626143025651404166112000677318672593865659995530588104236141006211387917173569012)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [51628402230519879400081822038190616662364040755041589535879341,256317068362263405726052529,31436639010990706176264,287751944694438015379026185,1257898210547538438770956185867,769323143817780604958698452144066861454931402169430387,6302295194155258715821658206831214719906509301600255652212,51628402230519879400011024030361311024164472936986486802133365,769323143817780604958698452144066861418891604933914998,51628402230519879400011020041946691409867243998452564552561015,31585856006337445146537394566922164745225755103502955522648536869482475896,6302295194155258715821657719964195728743560018821898678649,628634369298931227982598238760938335433217498681097078150479655290,35340406018991511846901901756313158729129088576708961944954975759543218555,4314014406615174785998767304237442145512271125838858409599288682131837,769323143817780604958698452144066861526988996207358335,6302295194155258715834289280582618932448021500957272486276,7927256305815309569609018002484888536899855963969926464550695673496629919831264903869114128547990682418983309,82030981171427442166503563836647854920668212142554585975810516227700355185370494427856322404433867161,3464723423825255235956492584093043877511381581260590756986291556889043,15603749382418232693279781289043870694420584159109133969645991460192486321910310679018,160783859582965834270087493691959759764168318404760122541412291493488771572865687570266409028422087516471824017301004473233832276858143257084,232514095203723539549290011892488864785900374457939746469214386506847514178047]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 54104937218336548434835690860846304169527869445015976564719362361785885901902767369036136059152937372004616007413478729389305579055265670884284449985470403427719900091434797729662632988133338719348285437388794916562996950576733546667417673646613548530555419632899401236939317113791932401843699965846321620661004530548512911473982090305321384307501143004691582820890055099348422138180201138339892298055488524445835484665077957028044835863272796222061229245383822208973954945487986919203403776205114037329120858738406006803658177390225292316269867353693544710315453383687826041954596654341084607795834657823381219790519432260942321927178100520379017542887089081857889730335475700340930955551389195706383453985774131656127909788420993951427714453699950653573230322878482292604206549689244967892881669047438181103578913614091397489007492570464834079656279523386682776505283092233410779995536650790484378680438973826880430967091522528808177778104603574919446038122588431501020362513336987664367132148981459634556288704063843061387374701898079075386061330463976218524666171126580232159862017622733021556448054111005812615312619622519721201673858286476763712166426572628914097419430235764165123499545886279869729534538508544700312845679219244741031935771245452675187111125346739569235389523066371717397165752756013230739147045839640944825725348869143186848042669061654255659295289619226416738913781632339490246190124689156463082783419079694530966802502206800044865738397060868407876382088579680264527594589585585431601626438485404710228907834514521576857276669077445668856521291158378984474851520910956720783999083811287739881086303772024364439339416195049880698892611704318303300415527052099763110481385615119587404875413059632429553456403229791551282637031755548296893257960610357747680398847605146002455244556530767483905943743089787841789468590176778729366385448492452723349292555854468021043493214478954084118396628541295419668433435428503905014002298897704932348114358689697785939292865420992808530554213731567480969062701979188795028100977145007469640392139875079482711031373551265543159814078291474393387326655896216584655759969858659421554113676788473899644772788768384292881174102722208713254121503585446160868432756681699228181997473987091108919102019334663606568126902578980830402726176697200378004362737860080418024675762310924989778087462686531854642174489104368035327496758122651894434364781010489187804252930226865954338307509082342392091064756099330235618371634305859259973487507085602018312997133253990941529542632660609528244234879998599677628430917308875355016631735573937054241764233264259361928381008478799846160308636392730720334299600266350061186097691985178900514866776623373924993834535224324234111034670606101947269483045505530002033376867347131437269114801237919351324049456016118339050909384825885596659278967146611957660985600800717047495753028626925526220302986187187063440628863856028434999365)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93911516579318921503747369646492536794298291499792]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 273 s17 12800 (Replay.Compact.unpack 273 12800 2577051939927843244621930014823089361406368030302902937815021736557829190016749017145504697185060025311721226940567884663899746722176135356731905754052108167875971984253247805592569054468690981783362551436617541009486513366309221922172143167961826831375398873308352880550428250303676396806723107762135013843796594846607618380590484801027905166565022903214105807688226636510801167407323162974604678723300545428130053359528119774120231377453176585406829032184108897549708940176493653017771156726221127462341692730269435289929369696026276477376291008264803031873937050320425695697807264302631522554894708591313284720968933772974222000610484467504679932392248218608083566282341955490068174862550278720831357930608946808720861426653290264351715380655571835055332604272845428796469454761072664092502900789386926944824157904746263699441951393551387758221850814846181558497898181645529768831939432005719637889065765069176792910071403208540982656151240928086702736820177602898101862325695381566614264985053187139480677262591694487186251244176584672593845587759026231028289333359890825068788796878914709757287540621506490192684979626365033265191732837252239675336689724150328066324074431266611523628898713765227119330262352316772714157291015620781770794684312273574816426510449897939438233529427693293388628458940384382356459304583526366204840632663968565395850310854355302552800773614351032706261110484778581568241135811141721678134669471225683025000920146908732541858113061)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187735676297596529385334448652710745100590101754000395206656 := by
  have h := step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))) 13072
  rw [show get s18 13072 = 231584178528552284187735676297596529385334448652710745100590101754000395206656 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have bit2 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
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
  have bit8 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187735676297596529385334448652710745100590101754000395206656 : Nat).testBit i → i=29 ∨ i=52 ∨ i=57 ∨ i=65 ∨ i=112 ∨ i=121 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187735676297596529385334448652710745100590101754000395206656 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187735676297596529385334448652710745100590101754000395206656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187735676297596529385334448652710745100590101754000395206656 : Nat).testBit i.val → i.val=29 ∨ i.val=52 ∨ i.val=57 ∨ i.val=65 ∨ i.val=112 ∨ i.val=121 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
