import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 2348851203))) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059))) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541))) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 90719709601923) (leaf 39033669476355))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 40134925950981) (leaf 40134926016521))) (.fork (leaf 84122371432581) (.fork (leaf 110511187435657) (leaf 7379454313395251101828))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41232692764675) (leaf 41234571812867))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 42334217674757))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 95118293049477))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 44532435656717) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 98416291111043) (leaf 85222285795459))) (.fork (leaf 116008611373187) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 46731190509573))) (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657363)) (.fork (leaf 99516071190675) (leaf 117108257235091))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516339626131) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (leaf 1237015))))) (.fork (.fork (.fork (leaf 84023517546404981246148614) (.fork (leaf 100615582834835) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31338296188951) (leaf 48932092846103)) (.fork (leaf 119307280507029) (leaf 6789122479188201341064))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 32437673631771)))) (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 87421711769747))) (.fork (leaf 120407194837147) (.fork (leaf 8043618172539877081226) (leaf 1286173))))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (.fork (leaf 121506840682637) (leaf 121506572181645))) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915343)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 86441664369572064459407374) (leaf 7010483411371519295630))) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843072142) (leaf 1318945)))) (.fork (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 53328528793625))) (.fork (.fork (leaf 35736342749201) (leaf 53330676293663)) (.fork (leaf 53330676293649) (leaf 88521357631641))))) (.fork (.fork (.fork (leaf 88521357631633) (.fork (leaf 123705863954589) (leaf 88521357598865))) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193)))) (.fork (.fork (leaf 123705863905425) (.fork (leaf 1335331) (leaf 23641983311875))) (.fork (.fork (leaf 23642117529603) (leaf 91820295217283)) (.fork (leaf 98417364983939) (leaf 124805644050563))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (leaf 24741763391523) (.fork (leaf 29140078338083) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 99517413499043) (leaf 125905692565667))))) (.fork (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 8412490009117514285188)))) (.fork (.fork (leaf 8412526037914533249156) (.fork (leaf 1368103) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 57728185999399) (.fork (leaf 89464347790445215167578120) (leaf 1400875))) (.fork (leaf 32438747504683) (.fork (leaf 58827026571307) (leaf 32438613270563)))) (.fork (.fork (leaf 58827831877675) (.fork (leaf 32438747488291) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (leaf 8633913991695749628042))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596))) (.fork (leaf 90673421238059478307602444) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))) (.fork (.fork (leaf 8707655931444491223180) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (.fork (leaf 1433647) (leaf 61026049810447)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 8781505959783715651726))) (.fork (leaf 1450033) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 62125695688745))) (.fork (leaf 62126769446959) (.fork (leaf 62125695688721) (leaf 35737416605737))))) (.fork (.fork (.fork (leaf 62125695672361) (.fork (leaf 62126769446957) (leaf 35737416572945))) (.fork (leaf 62126769446953) (.fork (leaf 62125695639569) (leaf 62126769446929)))) (.fork (.fork (leaf 97318524526737) (.fork (leaf 132503030849709) (leaf 132503030833297))) (.fork (.fork (leaf 8855301943827497287824) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225878437923))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133602810945699))) (.fork (leaf 133602810945683) (.fork (leaf 133602945163427) (leaf 133602945163411)))) (.fork (.fork (leaf 1482805) (.fork (leaf 93091568025196665124454420) (leaf 99517816152213))) (.fork (leaf 6936804533563976614036) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956))))) (.fork (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (leaf 1499191) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953542185) (leaf 35737953542169))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737953443865) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (leaf 136901614297241) (.fork (leaf 136901614280857) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665770) (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218))) (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 68723839311931))))) (.fork (.fork (.fork (leaf 33539064504365) (.fork (leaf 68723570860085) (leaf 68723570860077))) (.fork (leaf 68723570860061) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 68723570745373))) (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583))) (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 9371810785588751483038))) (.fork (.fork (leaf 35738222010417) (leaf 35738222010401)) (.fork (leaf 70922862567481) (leaf 96718788228421268288176160))))) (.fork (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 125908377182341) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 5839069255) (.fork (leaf 6912811079) (leaf 807167736395659413314345648134))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 15503909063) (leaf 15503777927))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 57729259987013) (.fork (leaf 48933703852103) (leaf 57729796874311)))) (.fork (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 99135754527527676485861384))) (.fork (leaf 128107668906183) (.fork (leaf 128106595147913) (leaf 74))))) (.fork (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331)))) (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 42336231399437) (leaf 59929625469003))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 44535523139655))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 1712209) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62127843385361) (leaf 62128917192721)) (.fork (leaf 101553310987325458780586000) (leaf 132506252353741))))) (.fork (.fork (.fork (leaf 132505178579089) (.fork (leaf 123709085524113) (leaf 132506252353681))) (.fork (leaf 63228026200147) (.fork (leaf 133605092925651) (leaf 133604958691475)))) (.fork (.fork (leaf 133605361377491) (.fork (leaf 8043744303020015894674) (leaf 1744981))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (leaf 1761367) (.fork (leaf 119311441748167) (leaf 122610110881991)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (leaf 118211661586583) (.fork (leaf 9076798002144061571222) (leaf 1777753))))) (.fork (.fork (.fork (leaf 53332287332425) (.fork (leaf 53332287332377) (leaf 103972048137830297584074776))) (.fork (leaf 136903762043093) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (leaf 136904298930329))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 52233044189259))) (.fork (leaf 52232909840411) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)))) (.fork (.fork (leaf 121510733439179) (.fork (leaf 122610245066955) (leaf 138003676356811))) (.fork (.fork (leaf 122610245001371) (leaf 1810525)) (.fork (leaf 68725987057755) (leaf 68725718605909))))) (.fork (.fork (.fork (leaf 68725987057749) (.fork (leaf 68725987057741) (leaf 68725987057693))) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103322218715) (leaf 123709890977949))) (.fork (.fork (leaf 139103053766813) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 1826911) (.fork (leaf 69825498701915) (leaf 69825498701911)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105785658228184424664186958) (.fork (leaf 123710025195735) (leaf 140202833862875))))) (.fork (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 140202833862815))) (.fork (leaf 140202699612375) (.fork (leaf 122610245099679) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (leaf 106390194929471084095537184))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (leaf 123710025212121) (.fork (leaf 9445746397716005191840) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (leaf 63228697403427) (.fork (leaf 133606166798563) (leaf 133606435234019))))) (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 133606435217571))) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 107598678076773038304280612)))) (.fork (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678058756990325784612) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132901) (leaf 9003074085041039229092)) (.fork (leaf 9003074083391570215076) (leaf 1892455))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108608643271) (.fork (leaf 131407277777095) (leaf 128108608413863))) (.fork (leaf 127008828350631) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (.fork (leaf 62129454227529) (leaf 62129454227497))) (.fork (leaf 62129453998121) (.fork (leaf 136904835916005) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (leaf 8855486620552901755048) (.fork (leaf 1925227) (leaf 61030076604459)))) (.fork (.fork (leaf 109412288176133265261609002) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68727060930667) (leaf 62129722712109)) (.fork (leaf 68727060930661) (leaf 62129722662989))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 139104396091627)))) (.fork (.fork (leaf 132507057873069) (.fork (leaf 130307900350637) (leaf 139104127639725))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 9298240007368016167116) (.fork (leaf 8855504637150434525356) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (.fork (leaf 62129856929839) (leaf 69826572574823))) (.fork (.fork (leaf 69826572574767) (leaf 110620845065368920025317422)) (.fork (leaf 110621361574202983892762670) (leaf 132507192090799))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773452463))) (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 9445818464107210014896) (leaf 114))))) (.fork (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (leaf 7852679267) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332403)) (.fork (leaf 7718330419) (leaf 7718199347))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (leaf 16443662547) (.fork (leaf 16443662515) (leaf 16846348531)))) (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727329415269))))) (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (leaf 64329148571701) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 2023543))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826975260775) (.fork (leaf 69826975260759) (leaf 140204444672243))) (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (leaf 140204310421735) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 136905641238745))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))) (.fork (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683504187) (leaf 140204713140467))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 140204578857179))) (.fork (leaf 9372081034554964132026) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124))))) (.fork (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966)))) (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)) (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841393) (.fork (leaf 70927023841345) (leaf 70927023743073))) (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889525345)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926889394241) (leaf 70926084087873))) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3416479) (leaf 3482023))) (.fork (leaf 3547567) (.fork (leaf 3383707) (leaf 3178765)))) (.fork (.fork (leaf 3195149) (.fork (leaf 3293455) (leaf 3326223))) (.fork (.fork (leaf 3457297) (leaf 3195157)) (.fork (leaf 3326231) (leaf 3522845))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359007) (.fork (leaf 3522847) (leaf 3211559))) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3408169)))) (.fork (.fork (leaf 3424553) (.fork (leaf 3522857) (leaf 3244331))) (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3522861) (leaf 3359023))) (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3522863)))) (.fork (.fork (leaf 3375413) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3440955) (leaf 3473723))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3375425))) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729)))) (.fork (.fork (leaf 3506497) (.fork (leaf 3522881) (leaf 3547567))) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3260743))))) (.fork (.fork (.fork (leaf 3539273) (.fork (leaf 3162443) (leaf 3195211))) (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3178833)))) (.fork (.fork (leaf 3211601) (.fork (leaf 3244369) (leaf 3391829))) (.fork (.fork (leaf 3424597) (leaf 3277145)) (.fork (leaf 3359067) (leaf 3178845))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211615) (.fork (leaf 3318163) (leaf 3375457))) (.fork (leaf 3408225) (.fork (leaf 3473761) (leaf 3490145)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3539297) (leaf 3375461))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3539301))))) (.fork (.fork (.fork (leaf 3457387) (.fork (leaf 3211631) (leaf 3285391))) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3252619) (leaf 3449251)) (.fork (leaf 3187075) (leaf 3219847))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479))) (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3539325)))) (.fork (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255))) (.fork (leaf 3473791) (.fork (leaf 3506559) (leaf 3539327))))) (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931))) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 11543830572)))) (.fork (.fork (leaf 11678048302) (.fork (leaf 12080021511) (leaf 12080701492))) (.fork (.fork (leaf 1105999) (leaf 14228185172)) (.fork (leaf 15301927012) (leaf 16107233392))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046757502))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10604339230)))) (.fork (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))) (.fork (.fork (leaf 1138767) (leaf 14228217940)) (.fork (leaf 15301959780) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 16912572540) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 9664323600) (.fork (leaf 138548129792016) (leaf 86871619387416)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 138548666662936))) (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886)))) (.fork (.fork (leaf 98966650126366) (.fork (leaf 10603847710) (leaf 123155906297886))) (.fork (leaf 125354929586206) (.fork (leaf 131951999451166) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (.fork (leaf 98967589650476) (leaf 116559775957036))) (.fork (leaf 123156845821996) (.fork (leaf 125355869110316) (leaf 131952938975276)))) (.fork (.fork (leaf 138550008840236) (.fork (leaf 98967723868206) (leaf 11677589550))) (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (leaf 12080242740))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13893009460) (.fork (leaf 116560312827956) (leaf 123157382692916))) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 14227767375) (leaf 15033172047))) (.fork (.fork (leaf 15301640271) (leaf 16107044943)) (.fork (leaf 16912449615) (leaf 17046683727))))) (.fork (.fork (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876))) (.fork (leaf 138552693194836) (.fork (leaf 125359358771296) (leaf 131956428636256)))) (.fork (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138554572243056)) (.fork (leaf 139654083887216) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 8] (by decide)),⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 19, 35] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 7 0 [5, 15, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),(m.upC 9 1 [13, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [7, 31, 47] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 7] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 24, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨(m.upC 17 0 [16, 19, 21] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 1] (by decide)),⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 1, 49] (by decide)),⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩,⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 28, 52] (by decide)),⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 21 (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [20, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [22, 31, 55] (by decide)),⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 31, 55] (by decide)),⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.sepC 26 (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 31, 19] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 13, 61] (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [31, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩,⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 31 0 [29, 27, 23] (by decide)),(m.upC 31 0 [29, 27, 15] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩,⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.sepC 42 (by decide)),⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 35] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),⟨(m.upC 46 1 [44, 42, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨(m.upC 47 1 [46, 45, 43] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [51, 53, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩⟩,⟨(m.upC 50 1 [48, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 40] (by decide)),⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 58 0 [56, 62, 50] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [61, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 5 1 (by decide)),⟨(m.bitC 6 4 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 9 1 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 14 0 (by decide)),⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),⟨(m.bitC 19 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 5 (by decide)),(m.bitC 22 0 (by decide))⟩⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 22 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 0 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 4 (by decide)),⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 35 5 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),⟨(m.bitC 39 2 (by decide)),(m.bitC 41 1 (by decide))⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 3 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 46 1 (by decide)),⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 3 (by decide)),(m.bitC 47 4 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 47 5 (by decide)),(m.bitC 49 0 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩,⟨(m.bitC 62 3 (by decide)),⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 22 0 (by decide)),⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩,⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 41 0 (by decide))⟩⟩,⟨(m.pairC 21 0 47 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 38 1 (by decide)),⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [9395408896,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,46182978195467,81367350284300,151736094461965,81369497767950,151742536912911,310099059052560,327691245096977,362875617185810,362878838411283,332092513292310,393665164447767,340889143185432,464034445496345,393666775060506,94567933251612,94568470122525,367281180872734,393669459939359,499222576205856,376077810765857,23356280866,27651248163,57720213541,62015180838,62015639591,62013018152,178140481753130,230917039886379,195734815412268,230919187501101,178140479787054,230921334984751,512430675628080,512426378563633,398961164933269543421546547,58794086452,55033827381,63089512502,63086891063,34536232497912903700537,204530908565562,178141553659963,204529834561596,169343313154109,239718501879870,521227842523199,486039173369920,21745864770,25503961156,29798928454,21206896712,32174977212080062009417,477245766996042,490440443531339,543217001664588,477245765029965,490439906529358,472846644777039,208932176760912,208931637792849,490441517404242,486042933760083,490440980271188,552014705430613,490440978436182,34536448719079703908439,512434434576472,525629111111769,512434432610394,508035312357467,525628572143708,244120305373277,31947657310,33021399135,31410196576,31408623713,33021464674,31947067491,31946543204,31945494629,33020809318,33019236455,26576785512,22281818217,67385331819,65774129260,65773604973,65772556398,67385397359,67383169137,60941766770,56645750899,302267762492004626020765812,274909317206133,274909316681846,274909315633271,257312835670136,257312834621561,556419732115578,547622564827259,547622564302972,547622563254397,556418656276606,538822176313471,538822175264896,538817880297601,279307900653698,279307900129411,560817778692228,547623101763717,547623101239430,547623100190855,560817241297032,560817239724169,543220758712458,543216463745163,279309511921804,274910926442637,279308974526606,279308974002319,279308972953744,270508584964241,560818852565138,556420268658835,556420268134548,560818314645653,379611858025047785011482775,2416686261896018120986900336792,309522645737434884140306585,295005647204103767823323292,311907879299243541086212254,23909610725211147210911,4026765473,6174249122,10469216419,36780085413,38390698151,40538181801,44833149099,3490025645,4026896559,11543089329,37853958323,38390829237,41612054711,45907022009,129756600832186,129756063436987,129756062912700,402469848453309,398071264547006,398071264022719,402469311058112,402469310533825,394124871286943072905269442,33945864629959086248131,200133935993028,472847183614149,468448598134982,481643813507271,226526510551240,235322603573449,222127925072074,508035851194571,516831944216780,503637265715405,516832481087694,516831405248719,2337514919485463383937099796690,110874169555,379619974628471217820340437,257527913381994995692802263,111947911386,110876397788,114094936285,4209126706414113260082641113310,29856974723800339790458176694391007,3783414369405650210799482769632,461828554846805744978694370,473913975381508598435877091,24339961177120204072243441976840421,2060145022143449308805405741286,113021456615,116241895656,116243075309,301056917940763964056211695,2416735832577565334771339530482,36750364204313750999284,295010370147117758516138230,297423793991242605182685434,309521760167592166357209339,28042366043830084112637,229723062631056051436032254,478750269027835068952154369,102285480195,113022505220,27747218134252147839238,2535609513438380717716632736007,37783417958417406103817,309521760131528172886528266,308303240906006947791933715,4119990186111273874514359095572,2466236504464184582819367489814,470287788290532664729211160,20771653705709708188292620749050140,8600633083084023788327799076557086,67797605706495997883648211980384342306,301055294375075096216506661,3119739471842978618173023195432,664302963572076130396118206641637491347753,102283776300,309522645683402684265074989,20771653687573164220604610439745839,302266581756288517379789104,309521760077484981921517874,170161387157184808187556202357419348280,111948763449,28883300220580992939598538756723002,301056475002715806500065596,20771653702081897369456455469699395,25475914766627096899847914416869700,111950074183,301050276302176920407773516,114095001933,116242288974,1881880445346907620353327534415,309522645665377284733538640,2079960525695456527984223686993,165507466301828424719526007485348647252,297430878405763610013012309,2466237713242430244858865783126,2436495720376259463441191571799,2466273982050450724810612576600,308303240906033336071000409,37634654943360616010075,2535609513438380711117683921244,309521760131528172617109854,3763492480381408740881655828833,302266581756288516842918242,37192960000856571285861,37488324078818037895530,29856974740725743986936144111047020,696982703330798953933988280747377105998193,30830530399284500837764638853992818,3109780340941191454815375233395,4159629665732441675994727584116,301058836456188620449812854,3773395991840173693417729036663,70456386216624323759461067773664432507,309521760131547963826409852,115170382205,461828554846790351815905663,30992789678531565876414272769593729,116242420098,1938453072505124126963317885601132298506628,479948568225676996370370950,70452816175774495827795735522111000969,70457359891139638563532955323616924044,110873776525,696982703006230821012279327862065770959246,308312981777792938081489297,2535607095586705433272448356754,4248764971648702732978275488147,3783299521304960605267365433749,114097164695,29856974740725743986936139279012249,2436488466673677722497690833306,2535602259293131190784249074075,116242878877,30830530399284500837764638585557406,29856974740725743914825768682164640,3109858930269051490465220039073,3763492480676610742045980365218,22068380834827200363113491885986211,2416716485631858351272060948901,2436495720376259463445486866854,696982703574088768684406086027454928884144,3119749143249625618192473395635,85080734083956028483959120700346536373,2436488466673677724694029636023,2080014525801965732134944946546010033033658,3763492480381408725488492253627,3763492480381300654491941310909,111947452862,162184964378319173067663356096038965695,113021063616,3763492480381408776077034000833,36749337333016075899332,20203330221247183281264408661365197,2476177510334501825987165655502,305885979580639835958940111,114094019024,309522350517430315079471569,110873252306,109799772627,2080014525801965717620751525415156205392341,461828554846790343225610710,2416716485041508486718147039703,29856974723799011120428926998319577,24583548243775866126092999677252064,2436488466673677744486849548769,2466199027616526871086307971555,2535607095586795566837647446501,85080896313544063617944993504364597735,309522350535497500080345576,25475944477188039748974511996178921,111949287914,2466271563903663596975080739307,30830530401702795198825277953577452,30992789678531565876407676504609261,30992789678531565876407674893996526,29856974723800339718409370964759023,379620269776376397172642288,37192743583977506771444,3783299521304906568672933286389,85080896283817780883480220993607143926,304674690433802035743035895,696981374102783361978372380764608531010041,116241961466,114096771579,2436495720376259463439580762620,33649779844097590301182,290166106318236212539167231]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 232129428006544895311112201833369927180097452502673961211736553566478060392551864760741914865145998397511701248810691249383716158392694987807401420883479724478048585913859865906692477591631973687761086534548857478976713319438766942999609981958658962669090392763040866024815214821510369423554529484447793972441174302883265384679191741596622528900137142222281411114002500354722611038221836811273918954632707584600228805900020648215671960910933403311141971028528293893322594904360234346069953380582090886451879052911427116100121393210077407666316907540634200345821990544097821542986119169055881642743575713878831367441549007794631103965288991443885809158571032949926580784737309351666599352917243901206224890409202646345758991848397646736982860246912766552136788542856940388908242824372536380895354516246118348567256654110998270354305020598930485658814223840875330892028053512161225949873085390718268674183797192322452679860194988971537953803935046526538382282265178192641525496183149010895347171531399034725030931160919761105910862589597338704462341680846537401085719381102838312829697077601061742836258719068818324834832994688581626671162843821093580198629155685729113057916861417864543520155517683083310756849427894167920849138272357108180988158448746412619389333521870196007307221032930186534228375401179861763653399110003154215489135856210626913075985082967575682604796604962300455455789628151160664434907880607179374672016932281501502478251804183132045596206934474729784468021999360661489032496031178054211370806503918594992490783950059294168831825829712116203377507999183584295822333450375434112339084747748113433563680405092102519682813653154257178846732448358444226596516879898837916970332548980030633833826499794480105056314585839985126691063989284621827521318529553582531366577123428685923273349892215675690651455276489625227964286782877995668671860663638134515421306681478421950790053511589577487102582179802687839443415475889668228255210670331406272764518911035396021873051277289362338197963111006012264444185733994878181001765320930753742614681767323487666116836842007867173356526196825932651366280188176290322081621565872628527838731826455912572894368207406943908197913300996999575991420799785477239371202052071747553108834334490028398859580199765836077850746085134948779456855871685672628648355836834316007160871623862643049727974317976592342201790956977446969390741559489033333139959031089150508228031258883731934957040356030965270438052488721602421891561354498689523096631353417742508357523457258047493813512756711588887517917047577687700656738624639202775177462692020456116656858430661431287862536013934222324630549450872526268692064267208363548283308943747666354248182839291305946851480131118993448268929044722838521338546456687526685328942670639967752195746082012269730766433692836347013326559702319813000214224677036916922692076001178297520674572252138382053407239565231359105637699442863134827822389834042453044957115566006472040509126459213577602574586603265365125808495940080797606430167667282693255352493770647393657403203693207540814900140123652339127899723073726258938843096246892349074483076059717213584619708115363432888701746524213542490721383976429201936215561046942867068271735974084887069076137947030137692769092602482779016509131420329984391802722291203823322017878286204134907375861055230859112929012527100436637266580549497805851181964473594494113978155682222525817239886273521557364661641222379731566622749453819900135362966405339274794308746322809593875874747352907775579424155887884202932944456092965353585406656522374709167033430288246846746472156012919808349457797796669663840989275238285756267011168227105611140515171509675153272944418388469184660115582609308016935517408796064956677702207254135837808588362378414496825863081576197994677615585627064091271019762393636853685235283269933775664279023977667174361892264013232400901475864110068200287469987186311272856579962768733458073620320973626364141201081792101048171198897609913898604924527280664559149541273653059840697115639688026175572493112972253449533637741252207553328748269318017646891306835087215602146289471521500867525384420728054651481477911698632480514631535831138117673879745237362002079336092234653897141384844481243077629227335015114263741441328377362381498551091381800518156665487362)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [35420667275173707649536,23909718829193849737730,32321614270791040504331,3783299521305050712447506158092,3763492480381300700669818606095,25962752021863695313034906650055184,3773395996563116707419159269910,32026394321216353145369,470287197922664710911758875,3763492480381246595901639004700,459410703171527897864081950,11107023492215011105249692633261145115703153187,92816460955893591945312168934310462140422261346853,92816460961341433210555200297833442160137274167846,90989182582939310800141755860161421028419047821863,1355849125698288041545406121377428741067304,11107023490222142716782328337106785706557346345,90988468871970036766400486107501475947777046647338,11107039833746100705153248119410236429606097451,766338759124774830599555654862669875051065735608832557,745379363563851415898143940315351366213095761355510318,766338759793895212468190029895773926453503617681101359,93547211872565015266209417234330887100786611098160,3763492480381408751883483222580,2228553225847157128276899795509,3644650234838908650420291539511,33945143970446965805626,31583672463447323906619,29517817253581004345916,309522645737445879256584765,31436639013189729227326,360275537912893099765469759,442485446296811935570006592,336094070185619924984599106,355439244482743809409618500,423142632912737698656752197,406213243949297436000260679,379621450313938522672108104,257528946796054668970463817,297422908529495076428681802,297423793973223807016079948,2971186666981249111185874326093,3109856503562975099229216084558,4278446517043463291804777189967,493257378863210619048628816,113023029845,105504215639,475112864947218479671546457,475123491568991181428036187,484794307758040261008233053,108725244510,109799248479,109798986336,109799903841,11107045270952406166967480165994360985003266658,11107045270952406166967480165850245796927410787,11107045270952406166967480165598044217794663012,11107045270952406166967481051474105320080708197,11107045270952406166967480165778188202889482855,11107045270952406166967480164625266698282635880,90988914859642111319797598729046772708955250430569,90988914859642111319797625325414804230800047116908,90988914859642111319797597519383083331377693463149,30255578934535570723438,34682797512225863111279,4863988756925354610,1355809912093069853971296579413805899223669,1355809912093069852760452298415510931149432,32470161148247404024442,90986863000505780497178159346638084414018480804480,11107023490222142716782329813260642769039561348,90987933463503880846745062259613549552850305323654,3763492480381300689674971222664,302267467019820483630142090,85080896313483610685307660605618066061,85080896313483610685307660605617279633,11107023497534275897452413951666552951186690707,85080896313483610685307660606423372436,279811905220486822755186768686405522070,3763492480676610673863373525655,90988468871970037009789401351321521035144062079643,2228558059927122110506181628573,29856974723800044570495395517993633,2387020430027524740010880668323,90988468871972030608394163481310831658367467164326,33649959783549092663982,37783490024808610927280,95841587889,3109858921414632362678089487026,37191734672094974874292,19148892559436573398894741836927669,2287986436843855914930518725302,309522645611320897482625720,2228552016921805903403476980410,2535609509748491449034037269179,2535609513438380746312258523836,2337507670653596706381431476926,309518217906306051203830466,3109856503562993133419739550403,27156489905753658495686,259947093583189105867264714,309518217906306064357266124,51428246223543669852018814354722223855601662758936637259158223,30992789678531565876414268742537936,766338759258660969558800418943115394592739529015464659,34093618750726335107803,90986863000509768181165514094256795835200932451036,766338759793944188537984194524957601060927104655594208,309521760167550372834743010,3423140386208715492,11107083392547522576846403177167601816497853160,261155133526676654541411051,222466703393909317098967789,304676020545159103629890287,23204334450932379557535878146888433,2535609513438380730910772794099,3763492480381408725489834431221,3525804365175551058874964513528,290175846811524091260211962,95841325822,631635859755516942799583184777927449514752,92816460961341432886036646639259105395594558214913,2505891689789857803518000009986,90986863000497804723535450738035041895788013982468,217632326569434120623264517,2387032521352044518912463147782,6106198640188550294558337768100810247974046793148382089991,309521760131563356989199113,36306507388855183971083,297428369414349415783273229,2436557382677474330519436202766,28558890586300848794977315641627407,275661651120449283133969168,2466271568626570575564973413137,37488107906035924112153,302267762492004611255800602,2228552016921805903403476587292,170161387176995477069626962895728022304,295005647204103770776638241,36749301299813494133541,257528356446190115056554794,33797732162838648165167,16414045439516299805913073099222574590314287924,459410703171492704633393974,92451085644574815879470035562654837179511435727672,297422908529501671079777081,281709381649664939238495035,2535602259293131190783443768125,409780054101392363917962372643576178113301800073789376333956289345,3644650234838800546445638767427,745381190842491185453838980613551110582624842184692548,92451174891089818271973600250386162580904215876421,4090301392622498481252409873222,3783299521305122776650427077451,24339961188000683932649102191530831,33797822254624552358737,295005647150023189973275475,37191897052389272589141,227305210955813388692919129,35422018535405181604699,469077386569258153084982109,304682366351142062699189087,1355809912093119370360251421054753511347041,11106794799866833961249577697391387806790882149,3927605124642083686,11107039834410958091960949876213472101422895976,37783417916627104863081,37783417958408547636074,90986863000497804723446313010577396442849403507563,459410703171512495842431852,459410555597559907776631661,513811036672437910421017454,93547211872557039898244613677259386529882471437171,3525804362961725590651708674932,3525793483957514632296224035701,10304553583165017636569135665091447,29856964834787577992600490628911992,9087618921352024811390322480583545,85080896363065285472934564519535350650,85080734083947566003203784101304636283,83085512351595613066579389929799947132,37045548195469024039806,29856974723800044516414816594989951,2228535088418015971499210838913,309522350283243140362933122,2535602256193645803446979040131,2535607095586705494857716994948,26566410085638273340296,37488323869906533651338,37488324114002409984909,37191734672094975071118,2080014525801965732132583763304575209902991,461847149182795861154796433,24340129601038615233457584094712723,696982703574088819461061451322748981089172,696982703574088819461061451322750323266453,35420847241015636300694,11285543809947487582028023979825577173217219480,766340221518588971426208629625147500070430375647941529,309521759915322405422928794,430393531643407235837727644,34536502762275232355229,296213834703536110908838815,90988914859631477089955345152434577543221107528609,2535607095586795531661597348770,11107039825768623310308028724040503265691210659,3783299521305050719057461842853,2505855422014891020492617421734,1842265156787323341012868404135,2535609513438380704520614155176,2505855422014873001692840203177,3763488851832612035582506210219,3763492480381246611295070229420,3763488851832612105955277444013,26566410217580742480815,309522645737445878182712241,305885979580635433348993970,745381921860962346772175448688544842267229177880286131,263573280728146656814142389,2386996251363792715008245797814,309522645737434879845340087,25680461966938727551929,3179184777706134175465432159162,270825949751560991858004924,35420883269812655264702,24502408684908899884795727566803903,26566049797667009369024,165504139659804610639679128546722485185,20203696714369596246749858442810308,308312981777786339131888581,84416120086088964778120943507185505229,85080896432393562271902303833058972624,85080896283817784868445319669868368850,3496097430124663032834954892243,10385851605610567035968202602877909,3793203037191682791815397774294,2505817944576991548189960868823,2436547711122496689609221280728,6277859094679567230076483337899488654665352334090735752160,301050276284162521898816481,6277865081356719887454745126767310309635089934605501109224,3842681952546502449131768648681,6106031003025559392835263857109964124718549126777073341421,3763492480380958365525756187630,93547211872540424142619368162210225545369114416112,2535602259293131190792571589617,309522350427345129734837235,93547211583978318537434269007698211690495288382463]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 11057142361289020732960468474537129594747622953713536041676638931299510624520319807705843596152901693778267472984245430563575899557762204799189792723060973658859519634187058479849801428815503545966044896201084149498437558211161344036546462730003248412349909821616519845169418020165400387311181945317690723358079084051319321598372959710898897119434598058202784658199660962412501862485395175383291902540096330019983802149913303675522372042834508154359104581553737581724428384731320735521864220899319997368210342175212032406632204654565587446156087067005261688599605672092058121298302137900563549340709380769856823912943341096302497123014451043882358253131447911434765919559238911438743759447482790504204373157516108579806106628463105004178887690092797314783625875821956145756591214124193371862026148884868274044676304373055422181669261945935518147503696835640803971518445095552011453070127786713300959198882646166965529756752352234928636798185850628095620417184079000446472753088822981784008157497077558805481962856747364522388763709705696481579942694212337771321497415285037105855399581256398038019219390208484751405645731008643314237311786040340181641292966513270773755490352393325435171061193073499199042792732973237259449077512622658426664688146582949098982261213335052240103752600989500523013309969460932208237607371228097839778851454606082821916293549395966517586415834446362571740577635679891103446541397071935686615245239506786099884142317178963301881435641525346120716302490116139790135924982484133205323759348434564141719547296266311628498722908513801677976038908917728496449877298902961412732519253186316861474903275816022732152802956939255688909928152515600117970006163456885423386613364824089097572405965767710342862708988596617512028466163172093692977475146393918959812141644192497897463403832101336239746825368664748629055813716086429264184497156001657917334561686921247535327267307525240855070193592850302057214277503422024358451828412778168382630992715731564020090082178092704296353325395639480962733575988149687933308790879669205358820610172171769272262278956450169122500321655423079497010132428195724984261896575531275520725814893012032642099889081344735235841203502369409192268018108664680007403938051522016182429334589238908768509154598545790909724382199228740172163353597262635398124698555799440311298844483520833715679606174461536997779681235594659425341911938284918365198153505957963531888753413938127557020680447169653261162983208137597774398295461575835196012162592115881475111601725514222281202744494935309481653941968562622906367953447547988657007115805589355005665406323168330412842190946585086713344775737165922404073277052153202538191726706169792118846662783537207063445944229778138216339980740697723980499897138255299436982153428344867095892777898619758201216112186095217154959237856442342878788711011220074594567909206659249841688582898636397267129314811437624216147232715685736830093536849704770150225479676093690128799790517426465643404346497226327050441971108662747422493324830002407456102365852875598592019799965254138103845860472741615505504525871995276723688096188914540672835397736017328832312045421121622830143126230403884600525150571531351264204924738289884644788032022372379189329264014385956992680485054145429643970238033540737691049335035824686635901721724553679242438442432362192824274269778537944118475780333734547026213307114190685315985254182993665221774226431807769768913427286239966703009766268124415734081240612404355696281890274444952702738182877902302867215027377969759616111619368720084036295198167214722752536460321679016355725682459540862304703845991319051524916421827714460636386294411600123227571949452528579759886263582695376579533164322284464573877922794276220960814077565806114168677401989404855302868248076172935010717036152514722922790927915838365159588155944828858976697382892476531819159449651794128921871314589385965992760892844342840917664377121520329285759381826495226639127596436420261202691021871973116356024349111682338652)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [90988870252697891791855739578089112656242132947974,291384329783294536016401429,461828554846766162560095255,17039707665120274088873382851348301961787216920,309521759915375181712626714,2505855422015125207673240851483,2535607095586795531653274833948,745364381700181472769381749366461945742087793233138718,217627899927345770741666848,309522350283243135798514721,745381190530188177261415820353347925420102396620313639,301050571432061099081241641,301049538324314381729174581,29856974723800339592247008747099351,29856974723799454220641849069540569,421299187231150699586904842517586115101739965183244024809580008666,29856974723799454220597860818654429,3783299521305122741461758973151,2466271568626570575566047319264,3109849250008075445639591138529,2080014525801965701904715870424972638721252,3525783811222792113366019249385,6106162716477680138541584743809922605267739505364905006315,2436495720228649482054496195823,284124281611710407660213489,421299187231150699586726550904832159086262651131563490630227334386,1176403601040283824008903743760168660028596268757554419,1221300931339089161656121347905445773037393369365779700,1185383067100044891538347589456610401546329171189601525,1164430979627269067302979563694789768176541722253497590,1176403601040283824008904149844401558673563121645556983,1188376222453298580714828329909780450525617668149613816,421299187231150699586904978644492211530010256960446336311461287161,51428123441302575633199792717329243896756712922094920766100730,421299187231150699586905043986682839750057621484214052411584746747,165508845783010271029999256279255356669,11107110622448441762810362592906628391737496830,56377825827973983311103,51428221703619034056722398988172127537749932858449754942903564,290168910709783553533023502,28558900526089675608296524681811216,2139382853850607218198875575569,2228553225847157128277437027602,3451282941797586531023599494665624965617234307105902137111780362753300,696973396706349789276969820066295390442775,85080896283817785163665322033730819352,2466273990020326920764349256985,1822468994720084232015351911707,766340952447857154608878596725591358277917979048187165,31879288760580645819681,227305210955793597484274978,766340952269342327254261361792133941623359991765570852,290176585582277488735950117,309521760167576760308503849,745384842946127897596593249022143453156136652333421871,696981374102595161235836397127579852608816,2337507670653596706383847396658,37635645818847963878715,3763492480381408787072150279491,1188376222453298580714828329912200663654383713517704517,304675872592813963555411278,93547479525063540599577144924723593140193627247955,304675872088281060769830228,304671740017608549830268245,1604554069186609381551642023281,1713508509565073753039227360628,3451292827079230918150948620295256626801347807447190020027202107905416,2466234086612545340366073238921,85080734143402544896157597950016787854,36749301304219057395087,409768804161825849067823975265473531348465631769019184040230819216,307089591692866605198644632,275657519914511885409752473,301050276248096335847003564,1372184007727142941940791919974677682099631,93547211583978318537612562610079329889102687671733,28272909944782712665771369099997538977675318802199226239013847985112257977,301050276284162521898292666,3451282953449383238181310302398069180551289628034606804820783898334662,297422908529473087269967314,28272977364398047681503823421067644213300121455846813489418447918344738294,165503733981900770394419443748874524151,1897367392822467023723555401447436425663998531140387027171307401578080755172808191]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 195838066173519266837395816432740790795009212412538546044375500481564341604564316061694937368737905089315005792744545478416113742072958306117635788203307569525373761764395681939228394029826550359986623193785197884100316102337986969136106603550023447714136868476578260196226507517647263190205248515239488440013984518846422463673741777825192113351920096938122179724888841153331126659278181617901549807133921708009672670444400681742876917790567502228772978157395321608085443012905920938652751037678125065115723411214766246870018062691051940906207754762995170652349826511110909555709102105556517352754575919460376105123710471080024571803587865981144159956916298186537623729370533147986352117513361995524515203776635071312011803935852774265088335491273061727003153952293202972631699484431649809250719582377382858156575028454232406445476356157568104778339474030751382956854005397795450916636519621324116731713673155682396042731143988585837430442530912455223358703388411050696699244546578469956129888713547049635023613706712358637870209157384598527858394081695242214391239682964315225699829889733476468224556563987577580725962889634117642654075706908160872172082183804654244339531744398329771330956179349410564884752068183957402847715169133181237632339277489904019582806736643658597876946157795894157040188796554923112335385155632421965323304219775162390107139621564336040186981928566831440596851350206970111819211140645357181785191877258603185530984868178453884310104585800888780506417589854883366613728911681213345169118285515537061493699673678840990741456350053278873213293282816316390199708858676477762787212919823878312238895760179101753380188943972151043834028027572788656226445335663454578353926847729995929440670065706725033312941001037759538428809322863606001995975064938145964437012736486955315743298166321222940752004905735575769316729203090498973962220369604968798925558092338208200251691508531805746505786799520868688585476412533518476278383307023198289135766345315222127268326141882688843309286902251487777962022339237958371243465353388537125098165873333025588243157087849118919444384096287852146780765521772363911474066685517412771088572431172031954799863748899522269352115259469374033425401935213537920811349702918166197092219095203961530114603361663978940507624986911551741258669040719999192961099961996529447862494688242623117676981496941196529835404745901509219203912627641137386456367560774991147509151008162612554287460720075298988713184091145249681236109603582711490375414908296788843091821943247167054097463860609705904445662866411458795332744203536575348554689133174124694131772650965961578936735002738052889085404777652239100979764260813974734246372548251962120742511187222395837733476204981539306927966716072424781147264084762104756668551037830678134788755254840886634089755082014475106780610298580653529441954801846035229656081587798550565491972490283406219650590311157551386645436334807401652035764830662027923248622388405916015298341566267748993466037192896993575752248455942776011463102932471491762013147222890020015141028432884831339263868907551952733044112436883540800819800140780135858411039027996980885487376617784215465532738033122271067290639848884359684161576)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [31436548934595548845594,30992789678531565876379096182625842,745385576194847825272360970181831409308952672137319989,6228816243121226863909629223116287410403103902066188359246,252571494337902819915676777259990652505,165508845228355095101965197017213081205,4107749086650341023,51428123584977322351110012208967449645445628897574324270307020,90986863000506445111195872146487630351125540280018,4107678717906163412,309521760167611957566510805,11107110585226812408061398015754504413421803226,2337507670653596726175056697055,1862084288445315304944275396323,1393962079210132550226652353452274961651448,766338759659851155241114339036398740136456089838589689,51428221703607707419033084490556048980296381665047421465695994,51428221703620860933769062616819882143790828212224324858582779,51428221703616476428857069908065271089292679363165357060953852,51428221703618668681313066262442576616541753787694840959768317,309522350517430324744296190,305885979562621032960136959,305885979580635435764913920,272037974534283957713114881,301054999191141112865396482,1257880076069948437562737530627,10385831759876785952599403114960644,10304702158946406058651975116920581,85080896432375420562882314982115383046,85080896432375420562882314983457560327,257528946796050270118876936,253908023169185266345754480522927445769,11419337386787721590113454252237505382042605322,1257898212762012445133373871884,93547390322082746477074672843389252226125613274894,9168609895973645505203130618910480,81853548186593037870064481060550849173017295066898,766338759793944213129026645034512652396973792303552278,3763488853160777663870545041180,90986863000510433687668672995107599819587217299234,28272909859205828862103420327326007441496189542601721514789105000002033445,307093723817714255209830182,3525783811222792113367361427338,270825948634668285612562340,309522645665335493895428005,421299187329245390578409771389734371096661590808683857293006378960,421300393930573173958898450084621935405325528552411107867009259476,3451291181573496496695872031009652294385294306060277636611993182181368,28272950399514264355369191930916984914739337239008527774063212996549875711]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 467354491106445985361326695800413933180587785757612087606963812585068347593616022754760548080383010658018425351401348566442153653134900000988585215720930972501845898120668171744290225033383183345627178700035062094686171597620618041013444592676323621730103150556017215435323035139032830749078820502352300002650992638546666846165369159081747029807382754774419664086244690968275107337163364400878948713787851570285010222595687117326926298318131719327898272488663354364101530958104266504764738228234450417187399175153474910364552971907214357163419181007547224748175624213393985848500636493647683245696287519241553606132842568894402945945847404320610533604497516402228169751750244462035990447248534467272060602024527238520263151542560775152265687576545113852439459412392135862841186443701665823716933641355461964416764359932501714706331480187823863955109304842732563031504316026281450212405573876926316826816801017088827988245088555606209395830660706389356790649430688284041420835423974332784805275731361080814399636322500036081176257378235420350389436162154682064330442651378084839548332785112453935890002454376495336360995861897506926641543508177866447671729278074477013597311375078187417595117783816324592075421072829529858367222530107486487274436777291660811054768960933114359796719794378963743521237909516667389344022278467363785066670160382849606811453132286826352828449314032010388321803108992306937577849239518021266536996732308472304447189055083263696057231365566117306299107904860982091275749376436329895302263550761669169938267930565618621945874194118029828552663334536593160807379580299458107034344420015380239195989752374147717342978978281951639881000602706290756529962302858534331419566521579337377306284000425212115443518651016761661559480957812788714333506457525469078302951520569625318131362520909784896097464294366431444663717286123454397545322005754789102794717299074090523586275196987669001126913471459383102953081937844204628677769602013871508358599097294200857831898160510513578859814873089506876693838868840163966931340219183693477317938645440570450443978718812260898239274355244007438951550036832292805217241603599890595076313881871955048341735855008996513158214304113020014330239101552461578826754902753794393779192980549405597770179866397263167171387645762897161486120099525740718530583121701554645794634298675651116192178793934924866076948399635633983901127955634083832693841383461586000104534987284985106007574384042505057008882250436374613851003601779879854600146812923276957154922228593543746404907029049722587969035053725074229406181946050882707516687099501880077939123183317254929469672567315296343504042814880641040561932980757650689604284691951262698100306263429684568258442691984152231653858070532219554625250870474230798231946197372219092092920950212745043838207613123141181838143616282109775547720025353318237394168890436713748280797798526571650756201530184580300794242466936608160132072676825042441217631692631166205021058892284061176468332403088770604838042928248267333998647864009902633115923560034895490337055051127697197795248072)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [3451282941797586531018483926675538017760765325024624082229893370419250,309522350427358332196886581,6277847101230105617320683172192185602017510626186128300162,766338759659862046935392969891975620022685801494386821,24339961226686310358480019850041486,210375525024800367004915855,309521760131525973862291628,151546921076557315087465407751392008366,81756933848534357692519516704634181840,3451282941797586531010079043277575473463849215313135521262187111913732,24340010752750362510993420037789959,165507384894864844945265952432606910777,290164629966060217620011322,1257898212318335824243342088507,2080014525801965721247528984259043729512768,22342589623458510018690929115182933198971078098212350950139372440455129204745222428996,696982703330749425451641064552421783804280,3783299521305122776650426030465,24339961177118580614634365438302594,33507798548936882687172607150037385,22432411854889262750098,84415389364680805607074517873792260542,766338757474378127114341158014509205899292457171196370,270830672514492581113633236,3819448341754452438,25475964284228668315058909844969943,37191879022579613080025,301058836564314606005328346,307093723817687866930764251,309522350373271147880815069,24340010744287881575528233358891487,29856974723799011120373950611495393,301049243176385011509762531,297423793991242609478179300,11419370059208856137204249472094147087349094885,379619974628471217819818470,85080734143383199721626390246577936872,308310325320554328553396714,3525789855851890149130914535916,29856974723799454148540266781776366,11419370059208856137204249472094147087349094895,6106198636169331518138828300992935804110347171884935977456,279289906697023172663286258,231612009672820842349244832847576936286715472381776165814655947186000389708287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 72982645213037822933980025197693880122976636593715692448806617885040013823546016312344481932498990764745734848703489242215548280353991168462816654479430235252051827182132138155090325057535768225739690302850728252523199565807590748627880216360731657740642000180505489752539446705351628002985727633196508154917642297924339797371186040559646854955477719416978524340216897137974039188648503722084015856596607073097806381751499539322824161117579411926886914091554399247129334807744260817901262436021484513600484277726783960143742728142747937568763071606958502319867754194529319125801964250497775007383479436138818244167248766387903128252745322298083301451478622842169569751858511621030860453737758983703431230501899803111388846089916560181789332343271822038224054730959476315717226775828492821390486436238373289785508447249208248826914644162523518871481251307857170504309867129086558966294866795937301039084473327489406331829189530673580874812951333610154055445999058880114023414862635354981634173884192969277896448038925276164445530916480195730559351755192533048290234998621402871447327721045322959786779320027797436134215641142363213876665285706205962345839926489436162066160015403071329728756463455414459327219335563866141953097477580121977015420699903480778283174024783769755778726916151653021329035322623983572368883694538280033076555124429772691428401979965481381943081065350630939203048138913641728463862507115508979445202825747415484723470868084648392956269185661386976237844640785959338646152677717405293221073798017918609782791772736375040600658263286939541710811239924577142406987744526427241176372951670024436721025205899354483586960472741103268195414604573503788367900839302217626225490068612867862970794156795828618706047166673077028560152438515837853875387600177053881739850988970267423348894828628163038626872289635935671380442229373709634623772365542714761211867553647266466220960435272114392363030985315143658431377282921248255646648938541037151467054602516402941325363049782774394564292334006282177125305423006512542622719256837596338822135737393841794025173635149628603687643171909439351443913757705650636728572261042611391690628254441374894631703902353331243833589917991982000405888840513017583707056184420752353264048698732183064664388785400418456051342401276150868492949534062406232365453197174571803349658195910752486110094757495064421676040248129698029602189034394439053034107227013944038058373357942767819164123370736403104439384123444822098495187194795330690122682286354295672131689398031121643435869777651164979684723510818304734105615552206826147635313045733758040598905108662761248383743100673204079308237350306653716860816102585955532553806842884488727363399240447249902966179387343850996390243913802209789934294338383472793833542660362087054193617150703859088533317758123847302683603418121885325434543105573590915929590986908792669387272061797242779356197664408411489089316732534802270134455281288353943281923863741671015917870682862425518617195397867758733431660073905675426859386155130653905196621646062561144991152407860820833229672)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3109856503562993133414639049227,37783417923224175548941,208698694095027766174269825507474250254,127330231016539010934528467855154576693037621837016869853521717790915322020427334497376814,5709682289066254707347074467598609004345858610,309522645665315703492352565,421299791328647919872167604874584187887424613241526100831435364922,379621450331966111025306174,696982703574049205384822085774369082186309,51428221703616476428857069908065221558379347020464397351164486,3109858921119466405711731137095,308312390509119293929658952,6277847101230105617320682766454859414727003809147193170505,459410260233473144847768138,2525698735879272693659459164750,421299992195915426695535873532119736852951355283774262561643731542,421299188236494724123313667885043392497216748740943564174829853277,421299187329245390578409814945877418086587265024533222676585814622,275659882268902548737268319,421299187329245390578409814945877418146037401129902226971936725600,51428221703607707419033084490555999449383049322346461755906657,51428221703620860933769062616819832612877495869523365148793442,51428123453277025217091033222635830298249878215120578535529059,51428221703618668681313066262442527085628421444993881249978980,421299188236494724123313667876403167115892511118457646517606193765,421299188383614296046438998280798567104914810375257400204667951718,143603955205112771485461882783223713382397005404778,28272909920096930429864760487121890085229459845021645760159438347881978476,33647816052534278265454,421299188236494724123313667881055708490054960493666058595602831984,35422018535405177444977,421299187329245390578454427333950446164418364282985790475018214002,3451282952444581016025600467593214200739019888318899864536788556356211,51428123441302575633167095033885023816130366843657717872204404,28272909951355892637727067165227765493801179155507311594987021571630340725,145065456842443674403665567616235432574998011845238,28272909938199289052330651699111648041608152651012135981341523491671022199,151546921036939606610116493107076176504,26564482536201128417913,35418919665189675899514,1355848463355920025909220346241205811976829,2466273990020272877568820812648,2466203863319859333212623641452,28272909865788852138953380857096774239423368057294888996839691554417417069,231611677620542276722306095981336952997098549309276494441258608799646509833070,645089214593366045549965010595704033357612845805454566761610648431,659898755609256899929359733238720187902457468596156785531748129650,671417287510505342224444517516621641476955537206298282247364844403,651671232822650869718584887325933435417162706818695323887181536116,640152700921402427423500103048031981882283555759260264843741272949,646734719150687251592119979778261383902214499221794584297135709046,28272909865788852138953380857096796020153631507480040825348964464164215671,28272909865788852138953380857096796028130135505121821109234572146366520184,1499385808448518005788143410574062810816083218305678664939774678168977841760045405932587621242,28272909865788852138953380857096708898562211291292880909435289491040508795,231611677620542276722306095981337265294660897230161399956195056999594833779580,1043086265026529645096008947797887239802756730884724259493502372876751772669789080994466896766,25962752079892577412447866098555776,766339856142891075930016486977953165834724982884965252,231611677620542276722306095981336774623810715726922971843840255429627093719941,123142932282480130630610295125195751107213949803398,168832158606732632146441115094789921671,231611677620542276722306095981336953029776957000139330064819277999441412234120,162184314865784846490311425783475116940,3109834742898240070094595464078,85080896402679372780652826090961935247,140913421737757065752122049501915814804,1257883702847407281449993214870,301050276248127121098677144,301057655846588688633404314,24340129601038763005572956227247003,309522350427393520863943580,28272909865788852138953380857096796010848143051539526942876830090595015582,1393962082049669894737886212998422710754225,51428123579003070282072127639832807925537420406692173617339318,93547211872565017375629536033528007905126739385288,93547211872565015266209409980776311686583243021257,309522645665364093011073994,603951600660335894496090781031770270772663366715321507850071874507,297422908529495077502524380,93547211872561027582222055233157600265402401987575,766338759660036271507175281516273304598344295534337023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 237330856385588215102476298196733339692118320533810002978682013385018898775288298439008699226037211096494599208625816853601112930786067147706413188929268170754347139926226797881327265871273529700380701775679528158470062772326025052905259762403573044664237097276337622668673677160242089032253766248162176839682933218283450392734911573910537172127541186517053264247949869705562728452829491524064902609098439924265421472953678483384064551447525326117139927463881257521927935040623063397771434892834005791050930313134682289569808533512195196764808812529416010024252429474511315144135362897331718669453672594440413013232557657358650017498473463847087163072351227163775413667481009716355432683617207589439807665795527482253452017464688104749415942791627371942208041805150338224121968397973375357819743130083573626369411085649730917251015426982222487279570870629569740919467820683107486615855342177145405763087456537624599636074610057977695361657666291616614176991886671738403925031114796479781718101834311032549905497246759445663209585392439688943748312467464460179916200849864787925517859529997494354616065825250255574518301878734501791730144774488322690851284108875108710404661413523411990454230809625041812743713854135209624728008736341293922470682073522471229886060679887763827430163275496908452732271908470285913183058113846577946620645595310105898327440802416968297209542389328814386667593253309761852685548895697906987709526956474866501659609036105222289419048449125499585496695526139719936232151244707002304448668462363636855466990213921471267180194181266282468582367879305138647131152092880150288606757800387819998047524928795882910871557680465665102459973365698121311127658520398723672089498061445130628467613544877647876092809693134076356183506649959037605667704200572285207799576857795078977872572842946918814159811302708980047145280413564074219673757247324742611734352756216222908506727500476688899200344485557724598837302055582961612009645864096621287071687112809906931573616148903424672521845137356515433320829285982357191139040442980623341457170251471275638349481427068882137409715344238411316437719215417711872323514887518676454485758310558583827133698515971801969990897962612597541272728924830503931247536370840559726540730600352729220330451479775760672799712119335624610492686172476328294479933499758288284220138980167687585539979321240123831086053831370437484208140851442250545992568667219050343868126444169037709563278423286200835949584045485453517545575058918075417922636623015167157199377404223145589649395265278272367738637479764970304548839943692391119188920031404711955150764023527581891165783229030521526037574907552164157964889312921803516207646206103570355127544510373948529233170347198408344319601110712101643915955535798892262242025606820930491643853356967796667722443624897935344070139074739951747201873650549819771789021331578832552763778016820908299420766107367346130179145333352284715794475614642108885311360515011789852603567335528783115559864568357138669994396624527702040510449958858411541957895087597797441523166544591718238103211283003040624224960028810753168731859531968215569824212028149223351711287606645618784593304439165373752463027092442950452043227503763492990695567582935879179240997309)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2139382857244862179753859849216,11419337386784719743964837285195713413217819663,19797889998264751588655474400467985,36749175161640532417555,3451282953046373613003792378567842467505016848858145326202743518698516,309522645737445873887747103,37634672962161467300896,301058836402119036642303009,3644649025913053013596536544290,4090307440055771812398194138147,10304612958345951031786379854617639,253908023169185268706937721962045545512,165507384894864844945265943631678053417,680641837828663489052670360903226650926124,153552027870888401300790317,766338759124633270476379403471970163008970955135687732,5174360963117194438887455758878790776087780408,1355809912092951010516975851655916363750486,309521759861331986184182879,3783299521305122719464814517345,1355809912093139183449199947254108005899363,1355837828396257655857217814436495924436070,11107018028422928763363555397256560664152153192,165508926476841801946460556441203022954,168832158606732628604107654854815259758,24339961197672090489566136931359860,309521760077504773130820725,421299187329245390578409814945877418086602981060188212855856995450,28272963881133705089776889141160007859459851963674884321641349435253628033,29856974723799011426673701659516053,1556422815785883616203659889849525399325524336617149627860072695637956925177328434985856965782,1355845140691836252056445700186107265981595,3109849254287756101743765593253,70000334519961070254367263836629336882711268369258991105001814002715310273505231628111204957874429173,573442738585053874951916186997158004844609417655397427758189163733376621794088233955827930531512387083515,51428221703602957360294906437026335112199151441223108044528940,421299992196071084293062846857085632887171179917090640642358680878,90989360934425144361860793835950760827651888553264,28272909865788852138953380857096708893909913306045675354271964780059598130,3644650234838872560057064103222,640298125130854046207789458504066849387392289956904125036487890919062277341858751465366990875947851461417792458228859348611323556140655657647921052235930975,272037975092747905303879012,36749301304219056872805,1355839823455334558734527358174710124027239,25317301364679599437750147104832259872542636611672411397209988163377445791278414962037,1355837828639527722808800370119401125748086,231611677620542276722306095981337845141261307241677906775099843066082406735223,304684727138066730312473983,304675872178458608581352833,11330134394029411320545260635267997784866069891,93547211905236774788614662870536277283976563170692,93547211899790265104166545740499916857554551217543,2535609510633466722034417900937,1355837829288852038263234124807561261915530,11106930916136996814940350805180572150248283532,6277859094678095380895374320926066285036831012570489200013,165504139659804610639679128546722487695,309521760131495187268279696,1355809912092951010518009175568818759835026,231611678267587579153958851629574769703925098256859295193633762635581026639310,6277847118768303682144136830381625806570781059452633390552,3451292827882920631627758912172434188672568562994025835802558270315997,51428123453277025217091041863510347779514606820402089826754015,6106147749604876894078980189691541541095087223726010572258,745379728225647794631652379044240276524067297707728355,25317301364679599437750147104832259871446108921256675858508130967113140803224382774761,51428123453277025217091037875826360424773924192843416370191850,1383073043306353722543645614874120026365419,217629966953473944232959469,766338759660052605060787338009714832586069611646328303,51428123599955156684303290659088107954535298180131321439100407,11419337386787721590113450709868168078995791354,93547211888909205704226885380189532611567712247295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 356005435726235769859305915500644195151762674596343472825545387385281153500622526883876556544229507819629313888718220204976588741235818087495954812279075596371588758852333935352027920892717070164062865328069413559963132436737777511220274956359216371215462864663463796498894285520848301794203115137133333378898564010133550098191961287707452602686307237084166852185568066749144823245011951157031074348304676073425013767720984678361239604939520114768264154674845632981104587905637324485133909224634071045885502333791903927949522229693140872033714249384562810261302454568226377095717348423927924096423240077094526326284499781437259394367410371232420505535860677795786456108116610283980055930941077572550803593633741283932173252213659959848903298619349141047768796861445169595539380904844518865906940257152869286131915934661758518349837689496992156731316233089327434110974997970458647710932077285023082812163987187692108831839269138981354007798312386639755758267336574745668138913111058160877686016937193786307312176798294344666435083109869852661807162363161467063630408059992453315026857144325193710066708891729410594964982189074151819082995664394911212897812968904392885562604100371284812629548616743881826780798397225068752165865709332520945097633291617505083298411598561740074334074410422362979578181594209853376058890258248652555208676401182542909587513647894257620646513752640423120064791511950927420184556089419533052893087894747098953205158566248345799042417917398272128803186100594238412678021207879511620322030826707678528906773446170023528785821796089747578222170923213746224753777335838209528250397780605410668638163207516480040187326316697620400110888381701134403385027513817721605131988500465014634470462604942776880955881743077176658089174093780383752135284443563960268721158126473115297825659613410645277797781377038239205452532587661150847888135035289652576039342211533993358285196735945390156538887861477917663525507678929322054018801080210579284733400616462686694214877078137458608604815757729822962133710409184629393791081580865962910080276160899041681380911799430161532394544770187068831434960290129444540144807319428693186569766528620415775594290866470223168407230913277247122329398108840949025532091650357277257683256948741736814982273498855220012904182633450367607720711099704330348014526151632712587707641008241564116623606829789261785461392833810448824890175990586937687742485442215528323121009189980405722865028042794834675433577563153672663360480595347634857881349800047887294657082253995915651137261037599809625353099258730827578768212161768759513081510223178595497538748139873478358775841944403448935603851458902936954108787501000656585054273526940079015675947544344729733299103239397113854794739559620184788014940374960473962515987283910453004450557517897319272529438255421958778279258989540201324921346426867181048711176815300103276372322225769646774258851963249285643601573228747699920046045091779881575002164597465091831672883397749049896627809084255066809422131865259734318647321846336294830624285117922942168069331715339291984787436435408573718524173794556910417949439849612435226245589547500127133709580906988422292536396185151342001923422428398993597366262138629678553106356370428998)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [28272909859205828862067498808574557383120716003482935091606208080381091436,23131798860925212453751960514560268539602159437505548534015382968073599358439533321849,3763492480381408793662777597563,51428123453277025217091033222635899602340339262967276110618236,2535602259293131190784249077375,189993019505112746118610826397647143472354044997210647931407405504747992288610878305377921,745384844774963248386955810417342970918846722546638467,308312834077754950122184325,85080896432389933723465926091082079975,93547211807206209774948657647287857533687587708664,51428123453277025217091033222717078759565443179488690255634175,745379729519091016146428521253311936337672265054592769,90988691873974179022497210898409446925338494148357,281713662087026933195382534,6277847113287672542153250887117807683884719735742886354695,275661652219459536560627464,20203696699860567391509100359098121,16677027686300771458826,37488323869906533654283,231611677620542276722306095981337934431367015854267167925422007231372449455884,51428123576005894728771117264213875522028683455613777669824271,766338759883163530138219170453367980787964200204148498,288967659726609860668202772,421299188653333511238835437358513783802867855403781671805911342872,85080734004738746006905368801891884826,297422760919493896913395486,6277847101230105617320683821229290487442413234196996988705,736405378670589782150498047609630742251907981031939885,766340952447857181858377038802559713828812741881929520,1897368297558592138397043864299616736451055303572330437298156654094780262719463222,6277847101230105617320682766435013688472282118610790686520,6277847101230105617320682766435013688472210056614410919737,180784175798904427588505267738562010939,421299187329245390578409814945877174697632126652440852546805079882,15543196574248815254807605561582544995213363355776733467350564328255324176473348120530,26043881732821378235887833511895000,3451282942601178239618332624157336362461010192689709464923907925483502,156175039429247254452044833523663326327556420312396486485406060145955914478420315204624369,42188192178996559403631304100955132802217510347232349954682534580292624375,1897362867926743128070394976511358089908913397888033599909962635810789056974692346,90989449925069741525687740640691298799890986213371,1556478523092415627761183628928456653200979651217748694174155233814117161318822894294144851967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3721376128042991945433989385390879966024220506675727361817230852384415523615559912191063469222592226470125972515926490809268755986299102466617682824775379389850021694631958155300430814790552741751028312136896007356633532369256465463556454475129608975267742270029243455108882244619141665640606777400975100070456029016943387784966225073683468851746433636374608740688292691353328721632690103705227226159144152806200180704079823760139249242337732102027697124002307631342705978822337155435371417865834355588540945751646527369806257495324697287574178523417028203499422561261434273206826597773478798727051376690037682215256805218357490111823599906143818044618010786911946417308601018866666330258532064103851302376605592877327084051250617880890145734770776285538698395174939203525389440896970253733425945475688071777175378611639898013539237813231456592366997077676282996237185291753983928243552881243892738477652902051545385306993057216347526069613595590887535394918227846662341621078615768830742960046033542123662733167620323213272673010686208654256642414592286572536178074100977156217925271470781250586064972772681207044508153862839775608986025583726314473322339022366504043616646496548671970735307504968396771767530278487074327734101970633777835444212002532954486721526907642229002439658570695595029626458882937033191873676002272041116384277664447569298061840436136559143142860163973458949098153418112661559876267816481143778165177871773558067481708127673080495921156538051762590190067344537815427967493112394061974060697015807819533300243689968007116720426388549213631771165145743369196563550870574219164038758728921084062036807150262930040076425642736883184516496889130197652900785419528826315598888122196586528499939952349263105818519159501241791736900815013796193742534261326544346030530728047166706870621296747692969271171389923835498517709244487957565538991342852255659169986599127936880728013643187801177686663566862789035487337491378079909393289179023274977254710468212449844751695410481952899132774157542796783842072740638436952916488775988354040225717704009578452104922661429514390362706071112686965952525591259528427762819110473642926947572027394573188455468210215793352660064263212452490046985675404128383688480139924942762226287585923138641190653415151315502387321185128122742559760168135448454613055433716484139363215538730531866364585944697609856654077883307207418613431511709628366350370144587193335211397815140863100079860976454158959453878949017848109377649251205693712383193710736619623748743563604175153289064724820686941328161765164876892654171215370387237724236361379343499738420200919627110095777984204821708632256740424287639098212241808641554953229900923550229137176213966858412212686230585369990306659446863034100437167541380882666891555746886013183323594821504981451473434676275103680334373777391106222021875278522837803640132061923874524502917883163392243551805257626735572510737972277175848796480333991847904959214555204799434120416483621816102090655157362)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [231611677620542276722306095981337800550659944948177620414798797615273083936930,766338757295944939612455454820659119493874273685381376,2466248593722326672720104005889,2535602256193681858632277074181,51428221703615014927219739005147146632622477344483294672363794,745379362404212666241031724532012202649542543967297813,421300393930525267031352987420688510505093964956755595655218766107,421299188138415009507896780950109182680330112848852254628213203304,3109858921414632362676747084179,421299188236593499711561896274448205945043134546513739461839593882,1279385923004638064982344173044420347251451680260152494678054052045547917562645646773492621750,939897554639057572376120728935770824126163185273119172,249136462848167455917432644187899800229235730831472842111485536778216234311569637254560049217483882386940746046803018146088821194,301053965723053655208010188,421299188138415009507896780950109182680257576414195606153300222415,28272950399510044867811059368286065508402912349980363869590727380885086672,11240931389971527202511401709152583798708543954,156175039429277107541790060186086468170343222688006883030156571701670470622931240318280190,6228807262923613517257807799553423807944163152542936900095]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 10415945633433977486984063743906229016011263276416303552491474687359309199356922737520228865777549575694966749582537396514031692701752868524167405693446144995961939144955252701830153007073701985627862609740050490490121973960426490819073920616817762096145178058006293078111065837048051914328869883733678291933985231030826570885622553116067700570929784303838431009715083182093350727924901686024667636762891918975096481348443435638659902047048547922642793278745446722016657108312367758833825426800734961315365528578309784910704531939590861086824114969351059336788736482899680774086579314859658203068518163630061651364275120864938903417554123458795870306716821393888885131548305658191325806959250530004259288385740483025558153258356437507668697037858843100192796437139958972092701305679944950656596766065100306788770510404325366931318066453041186569468099020579161212445125174777950650842554613484273490629165702579443495021087146147263617672009028073837326656812021936647413111603491674047017647544671872076428323703758538353279111131914961707454114871924759689893314235175655739804613918997873766503076093033449677497347832576221632380232303729494920757657800531428523321243232486945954365871728789675937798050901905607806600816086844884280715575120222663703411980834111094414358876832942723047459432201180162276435491151101982840409744289243135907938432466241411809545211486542160797336899693445866626374084017601180609005598009887925110449289187356874413630440619399025997368875357332991413727180903197464165285806864587638435434579970082970491398066244498661316280988429551149626733305035151280778846240016869028547345594976512997812982216915672447228497014490137719987681173260417894630180733870779871640149433009507144788583761888846103120033259454259957146328928070384203675764795600548489084500100064281813711266169183902694927554691719879889941853020300977271388220308128817476718831416948229314753806437159229823848517088399710962441602944084896604998423069892172209181858721831045340341083417291634185922636990317605996496980446392468883456219468020492215101157191422123093117510105096056412309626788757309863251805624223704745171748858729249966485340653887560417118282517743462080257342723505350537930488038040101325009429039773197299023297549154695704721583061620885063687397629311340649958084155630332614477893791710844308750573632089085123539882463663511907166866667692639838607741620563179004552846843811706412754101821127476159917594671866041850762327503410204066211113335536746269671837430889816272896600562186296759443500466885377432394074164955123762612154240029270741579970317286819028350352023695624733607576952048002869463691170922281869877043464005238259231616856462029044693919457143769409394585829037237076263116124897132308925527157623764488790715102030889007043876410591873506744174570739150844436699528843380672)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766338757474378127114341286771153623955372709252473561,766338757474378127114341158012077777348334155193066249,766338757474378127114341227350031738257119514094511004,766340221518322190050704873159920200810160035714081706,127330048883868100990898798200820041552247922644467822569333968090297973738378104545780735]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 791748649831869800356902385061966983776300779606436341173597937089252687914175259158727722481709846628747443736624544757335136324880578571185295679217763279480144987351324720267214386440044174325413273393575430969977646527984223693198875837931007417062826654120936750984277413131601278023761881596891039527583554377162378204129641836407263258084581329749093675448711248502272387574129557754525193637173964291465497912245462397831215494501390638132846652134865238553610768087442382900764529850690927489362163046926607541848455315854086333557954277137618530288090832975558004722458324104566886025248380806647004471849077612363798591999615983828872516658843154368888132188498547551116356494653849580252323358423693140812476825527179590033408870081804570783740444126832940800398202186288189262576795523582493309352333477684464173125098686812827508944768728513375031900553419549317432051793845616261366038530322302297144215920964142776857092995349225312395641959651811511836632747555374260773735368800058290607715294584081730264946518138870753433957097117630490231007208429837864253099639021230736392826978463062297254415599568615125826296486584411725474274260144667892606626609190131652203133120968129408312665316834105092538091668391578864255406082024116464887916820814508297206164102255555351001458455400327608561109835083672484928874598969188759110301360404067069417237478919546767643848240710342405964991835352584766479734835971513056473830552971434467016697548203140030785702584464467400012180758872329918307409971012281735775156006784790263250459407439318526896508895313537213223116754170891078245926363535655045381379012465624710467723211243228408516033342222635071893721839324381766954461880221731207578245133229076303757155572999771524280906310907636943794946973688514995828243314185890193875680810289676758456508724131639541947784859880602783255514486130511217817735249328166409068818373101252515109473606802628999096046357881831699903623714109182821355292232003749968453064908687654106293731816548776484114500938930719722723694949947181304412744821320571225412837195050606261048181437272458439046531718653085260925622894128870080411131023080646930461302692218498800063977247805810235690586551094955723149989238112750071418426931371716827619760262200188752891473380552221308760060718271337965103463980884830941378810148256625723817433216106501997465442124635863386417047461208014823516260143964080791072582729395014895064519130737323866621163867181063861755255316937445980780752738747917914473075352768188009561868863526601305669558634214083214997236928602590859130150321583480544261983579063472780282997362144028775896538977200367833877558242604206924850974029581836395687139858539178071442442974541632680358529706050456772325845845892049734428681234458593696486261696691419841383470429802197635017399781455788509406382222297264658929126753016)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [93547211605759048720012348390146213055216571687947]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 12 s10 9216 (Replay.Compact.unpack 12 9216 7037666413745403243763354010128508268116402134295148491181864)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 116696714934482728207097393976186081304128493593872626553840750735177751199744 := by
  have h := step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))) 9227
  rw [show get s11 9227 = 116696714934482728207097393976186081304128493593872626553840750735177751199744 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 124 = true := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (116696714934482728207097393976186081304128493593872626553840750735177751199744 : Nat).testBit i → i=41 ∨ i=57 ∨ i=59 ∨ i=65 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=188 ∨ i=192 ∨ i=249 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (116696714934482728207097393976186081304128493593872626553840750735177751199744 : Nat) < 2^k := lt_of_lt_of_le (show (116696714934482728207097393976186081304128493593872626553840750735177751199744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (116696714934482728207097393976186081304128493593872626553840750735177751199744 : Nat).testBit i.val → i.val=41 ∨ i.val=57 ∨ i.val=59 ∨ i.val=65 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=188 ∨ i.val=192 ∨ i.val=249 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
