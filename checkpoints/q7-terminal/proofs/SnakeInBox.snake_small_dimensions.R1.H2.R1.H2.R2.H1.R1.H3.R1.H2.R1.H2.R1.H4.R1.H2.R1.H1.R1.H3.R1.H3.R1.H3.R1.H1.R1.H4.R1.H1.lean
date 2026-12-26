import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 77524764762243) (leaf 90718904295555)) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 110512261111941) (leaf 92919001391241))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 7379382255801213173892) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043)))) (.fork (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (leaf 24740957921293))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 112709673787525))) (.fork (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 88520417992841) (.fork (leaf 97317584773261) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)))) (.fork (.fork (leaf 12645793161219) (.fork (leaf 14844816416771) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403))) (.fork (.fork (leaf 46731190509587) (leaf 15944596496389)) (.fork (leaf 46731190542357) (leaf 46731190509573)))) (.fork (.fork (leaf 117108257235091) (.fork (leaf 117108257235077) (leaf 6641530511650192507012))) (.fork (.fork (leaf 7822230220957885309074) (leaf 7822230220957683957892)) (.fork (leaf 7822230220957885309060) (leaf 1237015))))) (.fork (.fork (.fork (leaf 47830433718291) (.fork (leaf 47830836387863) (leaf 87421443301523))) (.fork (.fork (leaf 100615582834835) (leaf 100615985504407)) (.fork (leaf 118208171548823) (leaf 118209782161559)))) (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782145171) (leaf 118209782210711))) (.fork (.fork (leaf 7895918115861830975622) (leaf 1253401)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307817394327) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 17044376608787) (.fork (leaf 32437673631771) (leaf 50029859676187))) (.fork (.fork (leaf 32437673615379) (leaf 85232590957989897410068490)) (.fork (leaf 102815008776339) (leaf 120409073901723))))) (.fork (.fork (.fork (leaf 120409073868947) (.fork (leaf 8043492070650799079562) (leaf 51129237020685))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084)) (.fork (leaf 85837127663781805736280076) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 1302559) (.fork (leaf 52228882915351) (leaf 52228882915343))) (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 122606352326811))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 122606218076311) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945)))) (.fork (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 53328528793617) (leaf 53330676293663)) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 53330676293661) (.fork (leaf 35736342700049) (leaf 53328528744465))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 88521357598865) (leaf 123705863954585)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 8265006124671624773784))) (.fork (.fork (leaf 8265006124671624773776) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 54428308889603) (.fork (leaf 94019318472835) (leaf 94019452690563))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 125905424130211) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412526040113556504708))))) (.fork (.fork (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 56628003266595))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875364007))) (.fork (.fork (leaf 8486285992611741450374) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 101716705222823))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104984289445) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)))) (.fork (.fork (leaf 8560118009301034107016) (.fork (leaf 1400875) (leaf 25841543503907))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58826892337187) (leaf 58827831877675))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 8707709976289488437388))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 131403519221931))) (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)))) (.fork (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))) (.fork (.fork (leaf 35737416622125) (leaf 62125695688749)) (.fork (leaf 35737416622097) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62125695672337))) (.fork (.fork (leaf 62126769446929) (leaf 97318524526737)) (.fork (leaf 97318524493969) (leaf 132503030849705)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 132503030833321) (leaf 132503030800529))) (.fork (.fork (leaf 8855301943827497320592) (leaf 63225878437923)) (.fork (leaf 63225878437907) (leaf 133603213631667))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 135802102669463)) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 101717107875993) (.fork (leaf 136901614297257) (leaf 136901614297241))) (.fork (.fork (leaf 136901614182553) (leaf 9150449853405299277976)) (.fork (leaf 1531963) (leaf 94902964506261946789871642)))) (.fork (.fork (leaf 94905178124558541550665754) (.fork (leaf 94905178124558541550600218) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 33539064438813) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 1564735)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216705567) (leaf 69823216607263)) (.fork (leaf 105015911309487) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (.fork (leaf 105015911243935) (leaf 140200551866543))) (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759)))) (.fork (.fork (leaf 140200551768223) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704)) (.fork (leaf 96718788228420168508112928) (leaf 55531042086981))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 48933166964805) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 114912455614661) (leaf 119310502125765))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 14698520779))) (.fork (.fork (leaf 15772262603) (leaf 13758980235)) (.fork (leaf 15772377291) (leaf 14698504331))))) (.fork (.fork (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 1679437))) (.fork (.fork (leaf 44535388921925) (leaf 51132727140427)) (.fork (leaf 59928820162635) (leaf 44535388921869)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130305886871749) (leaf 112713566560397))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (.fork (leaf 53331750395921) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 101553901350691461298487368))))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (.fork (leaf 132505178579145) (leaf 132506252353741))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 63228026200147))) (.fork (.fork (leaf 63227623530515) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361344659))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 102762974726248130400632900) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510599237843)) (.fork (leaf 117112149942421) (leaf 134705007239381)))) (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232775721031) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))) (.fork (.fork (leaf 122610110881991) (leaf 122609976631495)) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 66526963769431))) (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 66526426865689))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526963769417) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 136904298930389) (leaf 123709622493337)) (.fork (leaf 136903762026697) (leaf 119311307448473))))) (.fork (.fork (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352)))) (.fork (.fork (.fork (leaf 52233044189259) (leaf 52232909840411)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 121510733373595)) (.fork (leaf 122610245066955) (leaf 122610245001371))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 53332555816989) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (leaf 53332555767837) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))))) (.fork (.fork (.fork (leaf 139103322218715) (.fork (leaf 139103053766869) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 139103322218701)) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))) (.fork (.fork (leaf 9298167940976811344028) (.fork (leaf 9298167940976811278492) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 53332690034775)) (.fork (leaf 69825498701915) (leaf 53332690034719))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 140202699612375) (leaf 140202699612319))))) (.fork (.fork (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 53332690051105) (leaf 53332690018337)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 9445746397716005126304) (leaf 63229100073059))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 128108474425541))) (.fork (.fork (leaf 130307497681093) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))))) (.fork (.fork (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332))) (.fork (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 9076870068535266394278))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66527500755045) (leaf 66528037642343))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66527500738633))) (.fork (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 128108608659625)))) (.fork (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 132506789388489))) (.fork (.fork (leaf 132506789388457) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (.fork (leaf 61030211084363) (leaf 67627280851019)) (.fork (leaf 59930564976683) (leaf 67627415068747)))) (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 138004750229707) (leaf 131407411765419)) (.fork (leaf 129207851638955) (leaf 9224444023324234498218))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1941613) (.fork (leaf 62129722712109) (leaf 68726792478821))) (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 62129722466349) (.fork (leaf 68726792429613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309)))) (.fork (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 9298240007368015970476))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826572574827) (leaf 69826572574823))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826572574767) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485231))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))))) (.fork (.fork (.fork (leaf 1974385) (.fork (leaf 62129856913489) (leaf 62129856913457))) (.fork (.fork (leaf 62129722695761) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (leaf 114))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (leaf 8255365235)))) (.fork (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275)))) (.fork (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731))) (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309313715) (leaf 75566940623010503428030642))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))) (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 139104664576229) (leaf 139104664576213))) (.fork (.fork (leaf 134706483732693) (leaf 9298276040562678857908)) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 140204444672243)) (.fork (leaf 136905775538407) (leaf 136905775538391)))) (.fork (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))) (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 66527500640313))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (leaf 9445854497302812360920)))) (.fork (.fork (leaf 9445854497302812360888) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 69827377979507) (leaf 68727732068459))))) (.fork (.fork (.fork (leaf 68727732068443) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (leaf 139105067229403)))) (.fork (.fork (leaf 139105067229371) (.fork (leaf 140204578857195) (leaf 140204578857179))) (.fork (.fork (leaf 140204578857147) (leaf 138005018665147)) (.fork (leaf 138005018534075) (leaf 2072701))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)))) (.fork (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))) (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106302))) (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841345))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70927023808577) (leaf 70927023743073))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023743041) (.fork (leaf 70927023611969) (leaf 70926889590897))) (.fork (.fork (leaf 70926889590881) (leaf 70926889590849)) (.fork (leaf 70926889525345) (leaf 70926889525313)))) (.fork (.fork (leaf 70926889394241) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3326211)) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3547567))) (.fork (.fork (leaf 3178761) (leaf 3211529)) (.fork (leaf 3326217) (leaf 3244303))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3326223) (.fork (leaf 3457297) (leaf 3424537))) (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3359007) (leaf 3178789)))) (.fork (.fork (leaf 3195173) (.fork (leaf 3195179) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3359035) (leaf 3350935))))) (.fork (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3473729) (leaf 3506497)) (.fork (leaf 3522881) (leaf 3195205)))) (.fork (.fork (.fork (leaf 3227973) (leaf 3162439)) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3293511) (leaf 3342663)) (.fork (leaf 3162443) (leaf 3195211))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3244363) (.fork (leaf 3342667) (leaf 3178833))) (.fork (.fork (leaf 3211601) (leaf 3342673)) (.fork (leaf 3391829) (leaf 3424597)))) (.fork (.fork (leaf 3424599) (.fork (leaf 3359067) (leaf 3211615))) (.fork (.fork (leaf 3318163) (leaf 3490145)) (.fork (leaf 3514795) (leaf 3391845))))) (.fork (.fork (.fork (leaf 3359079) (.fork (leaf 3178857) (leaf 3309929))) (.fork (.fork (leaf 3391851) (leaf 3457387)) (.fork (leaf 3244399) (leaf 3408241)))) (.fork (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))) (.fork (.fork (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138823) (leaf 10201653272)) (.fork (leaf 10604306462) (leaf 11678048302)))) (.fork (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 14228185172))) (.fork (.fork (leaf 17046757502) (leaf 10201686040)) (.fork (leaf 12080021515) (leaf 12080734260))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 86871082516496) (leaf 92368640737296))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 116557896908816) (leaf 123154966773776)))) (.fork (.fork (leaf 131951059927056) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 139648178307096))) (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 123155906297886) (leaf 131951999451166)))) (.fork (.fork (leaf 138549069316126) (.fork (leaf 139648580960286) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 123156577386536)) (.fork (leaf 131952670539816) (leaf 138549740404776))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98967723868206) (.fork (leaf 116559910174766) (leaf 123156980039726))) (.fork (.fork (leaf 131953073193006) (leaf 138550143057966)) (.fork (leaf 12080242740) (leaf 13893009460)))) (.fork (.fork (leaf 116560312827956) (.fork (leaf 123157382692916) (leaf 125356405981236))) (.fork (.fork (leaf 131953475846196) (leaf 136351522422836)) (.fork (leaf 138550545711156) (leaf 139650057355316))))) (.fork (.fork (.fork (leaf 17046683727) (.fork (leaf 123159530176596) (leaf 131955623329876))) (.fork (.fork (leaf 136353669906516) (leaf 131956428636256)) (.fork (leaf 136354475212896) (leaf 138553498501216)))) (.fork (.fork (.fork (leaf 139653010145376) (leaf 138553766936676)) (.fork (leaf 136355548954736) (leaf 138554572243056))) (.fork (.fork (leaf 139654083887216) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 15] (by decide)),⟨(m.upC 7 1 [5, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 0 [9, 10, 0] (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 11, 13, 25, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [11, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 8] (by decide)),⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.upC 14 0 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 12, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [16, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 26 1 [27, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩,⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [28, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)),⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.sepC 37 (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.sepC 41 (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 45, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 13] (by decide)),⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 44, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 60, 36] (by decide))⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 60, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.sepC 53 (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [53, 51, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [48, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩,⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.upC 59 0 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),⟨(m.upC 63 0 [62, 47, 31] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [61, 55, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 47, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩,⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 17 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 17 1 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩,⟨(m.bitC 31 5 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩,⟨⟨(m.bitC 39 1 (by decide)),(m.bitC 39 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 42 2 (by decide)),⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 47 4 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.bitC 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 50 0 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩,⟨⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩,⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 61 0 (by decide)),⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 25 0 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),⟨(m.pairC 25 0 47 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩,⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,81366276542475,81367350284300,151736094461965,310099059052558,362875617185807,433244361363472,327692318838801,362876690927634,433245435105299,362878838411284,433247582588949,433251877556246,50583172648984,59379265671193,332092513292314,340888606314523,340889143185436,393666775060509,464035519238174,85771840229407,94567933251616,217713235562529,376077273894946,376077810765859,499224186818596,57720213542,62015180839,53959954472,62015639593,57718050858,62013018155,195732667797549,230919187501102,178140479787055,230921334984752,459649822396465,442056560644148,512430675628085,477242006474806,512426378563639,398961164933269543421546553,63089053755,55033827388,63089512509,63086891070,34536232497912903700544,178141555494977,204530908565570,239715280654403,178141553659972,204529834561605,239718501879878,204529832726599,459650896138312,486040249208905,521223547293770,450852653797451,521227842523212,486039173369933,521223545458766,21745864784,25503961170,29798928468,21206896726,208931102888023,208930563919960,490440443531353,490439906529370,543218612277339,490439904563292,208932176760925,208931637792862,490441517404255,486042933760096,486042931925089,490440980271202,490440978436195,481642737930340,34536448719079703908453,244119770468454,512434434576487,525629111111784,512434432610409,525628572143722,244120844341355,270509123407980,239722258862189,270509660278894,244120305373295,525630184984688,521231599505521,552019000922226,525629646016627,516831405510772,31947657333,33021399158,31410196599,31409672312,31408623737,33021464698,31947067515,31946543228,31945494653,33020809342,33020285055,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,302267762492004626020765839,274910391472272,266113224183953,266113223659666,274909317206163,274909316681876,556419732115605,547622564827286,547622564302999,556418657849496,556418657325209,538822176313498,279308438048923,266113761120412,266113760596125,279307900653726,279307900129439,560817778692256,547623100190883,560817241297060,560817240772773,560817239724198,543220758712487,543216463745192,279309511921833,274910928015530,274910927491243,279308974526636,279308974002349,279308972953774,560818852565167,556420268658864,556420268134577,556420267086002,560818315169971,560818314645684,560818313597109,552017925607606,552013630640311,379611858025047785011482809,25962752060549764190503218990452923,3723878398533908715133967536317,295012731564574974149791935,23909610725211147210946,2416152772,4026765510,10469216455,36780085449,38390698187,40538181837,44833149135,3490025681,4026896595,7248122069,11543089367,37853958361,38390829275,41612054749,45907022047,129756063437024,129756062912737,411266478346466,402469311058147,402469310533860,411265404080357,411265403556070,391704363136410020340699367,391706724319651455163306216,31289353326164871090409,394124871286943072905269482,33945864629959086248171,200133935993068,186939257491693,481643276636398,468448598135023,481642737668336,235322603573489,508035851194610,516831944216819,503637265715444,516831405248757,2525699939344351588937154498806,110874169592,2476177510334501902959153615097,37635807919851809476859,2079965361398734984301899256061,110876397823,114094936320,29856974723800339790458176694391041,461828554846805744978694403,473913975381508598435877124,494455678061052546466844934,2297839181240535331792960917767,23041778044314926414897535674814729,3723878398829110705291095970058,295012731600610359648588044,2060145022143449308805405741325,2476152119350389026210031046927,2139382855178826834701491671312,303476392731339920553677073,116243075346,2060145021258005580073207730451,291385511383846930658562325,20771653705709708026163038458679576,461828554846805749273661722,295010370147117758516138268,278084965896596592349352222,3268312835528038054057002471712,291386101679666085457367330,102823137572,2416750342639168027681126224166,113023684904,297423793991242605182685482,308311653576219430940381484,28042366043830084112686,229723062631056051436032303,102284431666,3773395991840173693419877044531,696981374102783336584288512231770890441012,15416443854579744614076152982016309,110337495350,478750269027835068952154423,3819501137640591673,301050571450086497807700284,308304126367774272855937341,2525627403204806843238224007486,2198811231504886504404969623871,113022505280,2535609513438380717716632736065,37783417958417406103875,3783299521305122794240196153668,470287788290532664729211208,20771653705709708188292620749050188,470277161668759962972721485,67797605706495997883648211980384342353,309522645683378482124132691,2416744297419774144189433155924,309522645683402684265075029,1881890119114936044387171766614,27009186215327559356759,105505788248,3723877189608053071708579172698,309521760077484981921517915,461828407236833154376339806,3763492480381354750471275680097,309522645521242297663721830,10304702164991478401066422056653159,111948763496,309522645683343297752043882,309522645611327497235796332,309522645665370692764242285,10304702166201142054406405964435825,37783526058004213338483,37192671763905632932213,111950074230,2535592586410618522293267632503,309522645737421677652578680,284130628156466261864092025,37634727005355653271931,295012731672674566863458684,3723878399419406515654096589181,2357267556681259363553881133438,1881880445346907620353327534463,101211345281,2218609806404935159401411449220,2377066125382031045289468236168,302259054529800367040696715,2535609513438380752900200042893,297430878405763610013012366,2357267557714277038278685790609,309522645665335495506235797,2535609513438380695726400180630,2535609513438380695724521132439,2436495720376259463441191571864,36749283289814641971612,302259202175839138057359774,309522645611292299977789856,308303240906033336071000481,2535609513438380711117683921314,309521760131528172617109924,696981374102783336584288512231770889916838,302266581756288516842918313,37192960000856571285932,309522645611314291016176045,37193104116044647141810,33650104160455031427508,25475914766626949163754738743677366,5397422868257550026249611619783533401472405948,1782828317094343950865952018880,29856974740725743986936144111047106,30830530399284500837764638853992899,308312391481982579375968708,3773395991840173693417729036741,70456386216624323759461067773664432585,111946928586,86177124811,2535602259293131199580342620620,115170382285,94768239054,297423351269384840449135057,461828554846790351815905747,3367340786149004507199608328660,30992789678531565930422283925426645,3783298311641415349487571767766,30992789678531565876414272769593815,30992789678531565930457468298039768,301058541254246842370396635,297423793991242607867564511,101210690016,479958604479581744309408226,400169500385016218778800611,70457359891139638563532955323616924134,110873776615,3733781910583005487027845075432,2832560357779561272978568679916,302259497341767518455140845,301058836672297609680687598,3783299521304960605267365433840,114097164785,2047375332365407694500056957029573159162354,696981374102783355927101626065835537732083,691534197451419366315262964140858274222582,1257898213499594034883698889209,195868859424670205243167226,3723877189608053071699988222459,27585315141253940271372237661835773,30830530399284500837703066202313214,30506011840789780536651033703387647]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8830109294421028247725144120044861169203841099245588088931020471661536433705924785020538481381030570457795489210462289379189392330624454013064997956036786899857531841128379247910582485465521526875260467533389632234905707066299578832619501593842723916961067311320019777249379439494267503890047986441523363511591863909887371806102426627323136604431067976620806791082385577970821954426116045955916353913228824384472021804322375007700505754171185907031443466361437087331558539781341812075684322784012058220928968282576958554995402679981563509682177188763009201586920852084334739351423286695595376945391124506389063148675540991938565454988647725083278890097910860762077817211833489855415108922428782359806541140119355264464607756408451591236997966998259182231658890671491587257403272621450327977120074209483837539456568569957190643541467619206554398431581496713763898487666585180864107342840215488376754339131878266231860379142447308290293300388504790266779257961716796631723839330709720084592017102242813746532440677939170682914652409355458940642828200392236102453066478955294434947177726951980401344515408582173568527667514636439058492785005764115705407649821709978176624933060030049467401093053276753666448255388571382965890754589428450998463332954723701129687641739029309239559632925585190406958540897295954588495546767294674814938865635438408957530902546237186881671871323556424132747671517447516471473577589542957287232145989124386641596687814497682097817374572544497938826251437306095957783461826599778699506451534373438350489091785805742333853017089654478803282645091054257419120619195579380070739547040789394249601066480567456492624009644356640485950895294608303863182734249301706950289831194590713493095877419029544195435949418773975523084655060958633068585088024546926159720144211428252021060407544812309471408521322365147050836081072108091850490667862948213800901832901976457687747113693548991446848759356238725089130202539949293156973107109401936604061862780992115232754528777261693084830365297915938968042215727754162238948449260334826322269012254621236929781338776467957271391423464222323353570628532457182560924931478507554931682655482476455484237115692109232345972062720942479733013049048926215179983530751690599177332384675675039277999320880588810945254844159044115662368722142075583148155553961497788110675030092142404036670542462939596369165041441009744509873997596984227440827651960850255523462650278548665333105564475116711974881096460142756052049773615440617788630349322126511283073478905532151146165494153634527755226360133383703329703277549192635421460635988159907469045959321942559470412917919766136148112357857747134677534973284368585359109580352826417556764869015773897404075859165209077056209794659362340145111779291235575870188707448074459552744660830906869714304953704023575750018587159774658484523999344723785224477752521481753962473582111600177486435132809656066590572041935356968196878088958906757664672168887722479150111247437369291452740911627905427615075782743716862169881859068733298750667564312723273290390603029637331367124120576650621404489673552186370255189151830207199319732616849895813828566597672303787489690160232476179571413978753156438550907624999578315262568856560360732437009914213120185063179917389020938202168800431409674984120440436444647236222908834167264739498648553444993932903205782233350838368375096920122993387940104897975851513119242186484969905918952835599832817529411443324629103143211256559792587485801204925470831707198917384092641624302680643029131425200229620754157336984885211336321558028150804796837841881906232362327367681950504744596240757789749064318508436014170065409899197044937405551836215012997458423224002434437119567797431396689683791450662959116623150947198044634255336326777267241176160424036567800482018961088962067030846211874038365854264324086137464037701816346869919048490249505587936067089517897981617634410415216211492939582161529046504074468826879536072043352444794573540645612712055177400571578242333434610471761677691225264775528927297822127905311271649677419700391771829142500548055658427882923157357443033308668800209868756970076063933677275952519894255899036385145895812055091434888335301226076223158991536210914081905147611214826840112898550144356279434741371503250236464397465733491939860940863550249690494712660973483721730)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3723878398533908688737902825984,3763492480676610742045980365313,28558900509164714133691705498046979,2436495720376259463445486866948,25962752021863695313052498836361733,102821302791,696982703330828645146361929322973008728587,3763492480381408725488492253708,25962752021863695313034906650448405,30506011840789780536712618435154454,25962752096817538850997489246409240,111947452953,257527470516024240295744028,3179141250915274771736566305309,2476177510334501825987165655582,114094019103,113020539424,110873252385,28558900526089675536221329599468066,3733781910583041515824864039464,36749283289818937463339,105504739885,163514598081719703039442596497687450160,34831632655246777520690,111949287987,285340734711801393967174215,696981374102783355927101626065837685215817,83086648750900355681845256572353122891,489630011036498777707057746,3723878399124258614864468775509,32470161148251430589015,696973397761173752458366480077895551160922,84415795448678549124518348053125010012,454574999821002989960434270,37192743583977506771555,85080896283817780883480220993607144036,3723878398533872701733869458022,295011108088938300936131184,29856974733472189105270564448539249,85080409535713575534610490663407587955,166172485690399667443894345174160052854,32321614270791040504443,696970071039894946381681397786508253991548,297431911243254763545629309,25962752079892577412450068075025022,2436488466673677744489534001791,3763492480676610709047746138752,470287197922664710911758978,459410703171527897864082052,295012731564574974148907654,680637185043761743939122031412482794525319,2515784337298990773604500247177,2515784337298990663651726856842,2515783127635229228480132158091,2377133843235266637691430245004,308312538371295651678524045,278084522940494462989243022,2218658173032152656622277759631,2387030109256473998780303807120,2515764992124405432542358540945,170161387157173928150219480681946944146,2278072040624450910164612682387,170161387157173929478096823612882948756,2466254643222374047011697201817,3763492480381408751883483222683,30108185147923100734109,32173968282603196322462,33945143970446965805727,34535439789602838221472,31583672463447323906721,30108185147923906335395,36750039967126250623652,406215605132538870822867621,340930363831959589640278694,360275538129070279925764775,442483380261475680100225704,319167042423477278177628841,319167042423459685991584426,423138205676134613663027883,253902021312832249476518573,406215605402765844656951982,151133585431458815287268015,308303240906033340366492336,279289906697023172663087793,1257898213499540007081870234290,1257898213499503969488221246131,3783298311641415378067088446132,35049271596843900279592537636475573,493256788495342665231176374,493257378863210619048628919,4090301392622498481251604566713,4090296559280619463344416559803,4209143638755366494641562391229,4129915476241102157048018440895,4169524719433412293938318611137,105504936642,475123491568991181428036292,106579530437,109799379654,109798789831,109798986440,282920816586820938068792009,282920816586820935921308362,282920816586820932163211979,282920816586820940216275660,282920816586820934310695629,282920816586820934847566542,282920816586820942363759311,282920816586820932700082896,34536232493508411921105,2317687329479237118062435766994,30255578934535570723539,34682797512225863111380,4863988760683451095,26566446318966466548442,26566446288180140970720,37783417951811477476066,20284796639806441709950702827737830,1198451700629332496592531133162,2505892906980683557664488035052,276876482852898319552910061,35420883269812655395567,897986070980790432665326748704344868022670013302510324,291385954105665107338072821,249922448552422044946299815446302200566,30506962616218127946426125511299833,3819512132756706043,2416739461273719756116578145020,2317670402009005334650303419133,26043881732822558899625518589285118,20447046011897116604632826269274880,308312391481982578569745159,2476177510334501916162689405704,2436525944407211570107343934217,264782796933714012697236235,308303831273901288814613260,34978161647371867460365,2416739461273719729718365950734,696981374102476294813105850433238800831249,2466254644403037725323146433299,2198811229143595156785464644374,160190797717480926928280161294508757786,696981374102783355927101626065837685740315,304675870953345364148523804,31583672470044662272800,2387020430027524740010880537377,279289906678997778231399203,27599572119661793907498,27009276309303088255789,17769470778161000238398614088028975,3921925832277013384419533460273,32173968282603196486450,34535493832798366831411,36306615475246240863029,37783490024808610927417,309522350535433726526886714,3723985993964926174641591161659,37783526057994817868604,2268127411667122595333709861693,2307797108824709400086336639807,2436553755900015493231129432896,2297837972314715717163786212162,1393956766192847460915920222250672858993475,158193547912549007825072134718018425670,2436495720228595432264582239047,5397357526731373475494443725714463767805498185,2297896001934901052658784932682,295012731672674566862410571,2228558065830944903022669632333,2436538037945628872629344211790,2228535091959916952035344520015,1388516896887678726222996641882120607732565,1312271051200812572690389145513377599722326,1350403942564537833399225782042702287704919,15173025213057470253266557074019163,298634195532362128828273501,2436495720228595419067758449502,1339506269842891821955671142605384213730149,20041100651352135686653646905906022,18661936406338383357950305863603047,2357267556533577324573147829096,25962752021863400093072131648689001,309522645611320887280112490,302259202175839141010314092,20447154954256206821151155791467375,295010370201167567220511600,28042438110221288936306,1361289658887129437629985902476271889814390,2535592586705766480255890494327,31879811277092125315961,1285060426603059688532028858361087620944762,33208084954392925541244,3763492480381156550297638572925,34682725476627695506303,10259567930148826142444139167472692417766495106,2416720116099134423836301366147,285340734711810198651147140,259947093583189105867264902,2436561009897618968197820126088,461828554846816746537980810,30992789678531565876414268742538123,309522350427382521721099148,163512731624609156033699744005774742413,229723062631075845329589135,305895130084535885419647889,26566230119793120908178,3892234614885201898028365321108,4143813095423579029,273244834714925284021343126,2218658173032098613426749313943,85080734004727866412416634278225384345,3423140386208715675,304685908990807507532911516,3763488853161210035830299431838,20040902584573217726409714872488867,2278081712621303637556715983780,31288920883831541240742,162184639830034395465161396604795720618,658865096222845462188230499495441822290859,1393966071762393435437805553904435550884781,2535592586410672580881959850926,35273309543754053522351,3763492480676610709049088316336,303470489178688600149726130,3723877189608053051911195857844,30506011840789780536712614946050997,295009779797257610433041335,33059303711606328693689,11017880379184799089522345387263593707629843388,3763491271455481086042254513087,395860426494914,36749337333015270101955,309522350535497504375313348,2515764992124333300174819038149,170161711735163211440048912316520600520,1782829525430318214067821089738,309522350373323924439929805,2387032521352242679496432882639,2416735833167915194939288622032,20528215254729396253992505972134865,309522645521213711166444498,2535609513438380717724418380755,308303093242002159461766100,297423351251352848142472149,763340122917422698547966471009646842069003701438780382,309521760131583148199023585,2476167837747515529981718926306,20771713134087214659384079620969446,37635789863667294770154,34536394557122156008427,309521760131563356989199341,36306507388855183971311,2476167837747515523384649159664,297423794045288006176936945,305892768721132862574302196,302264220284781517201019893,391706724553847431879594998,238184952586128548187149303,2228552017806835285576793920505,25962742176372263129407868882031611,2099763938661282206735015777277,11419337390112333488414810931746374066699375615]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 164780269517773749295954882213262441612123844608735709677970154846378161329541804283034121196975114164479377017958270616839013365810820820946829580131128830259659209862498442957558664354132527080111343153815570078670577358012958634791895615901897103398358356644827593324033263926583181538042983998718176734495665178465426741547805109419860980534908717913931709367821419238763246773594931356892941332389558393816495185869302138441442517881768800446689417069501394240139164135118873771692493542587619362868007092612779395606956673158512144657452456033409357214630770165884525929562074912731740605572585837036058951512668171643136167468643771858358518087123081556487781322777033668933255464144912320829249415766001424313104495495511596400631516642017740244033582203302455029746369287962345441455717754831607341694998740328221215633409544348342317956698199588331513546001118626878766198027887895723138848020989204453823345182744405176760752777122381342957988741746155795351820815484499978523185816584782696901652684120780775134093712001964912275092112340944104965739300200243714304745532982016922421595337828454899755835179389359537601725069063616496659010979551386077505022157258147203104432675319727905515390580743632376750451017930210311861831046788145642516876802262163745523303167122067145155571201852921069948326224612977999102886210081235055744967661737175127368405799491284313994736355210681902402817031347893136414731074398050546976433401583006718691614325471205305539134002733830609182737431655295872697811045274825792604950457500096207139201503782208366693509270605220736327822937898018189537273894511088865467202487238906365548408897906684594890298593139248453231111049064492253499020782630724107225984263364144872458070607330971970110345481653743336605833184425301719214053994351472236584568019930480364050998216123842568746177059361135937084622217325061255762972136000184476809513435721342410285136297258301501137244898829362833723857600001628354956150779609213664593085859686452306079102177009979750473663764900749981938973632299073459675636994031944714199205768372768517650131198838681041783728892976516139611282676122480816740834857853780353204580135054310417469967607943176344916317807263369069311855451391089978257210590321264817230841048504084225845308703802150093753176284133906511500672323991261035229895243633183998376417317122748210429803183967945419753330257078452281703538582754273295997329567795546640251418687182876713375603974619777911308424861987842855444943464527013491317715674340993062174876208717791315817326429751980941906968828755567776848209410136212350239069539101559142162685407565919137831648211726164692755641646639930562096913371027112775159848002437143554588629199168193213837395023969880329210660682848559197589363943258605313605089483147199678719201374493654922106156057554544777528365153808340769645462821610963001051713059962273862869207751657478378669655976177043470830791176470799738549771140259882633200835518022864523012176203495412069602219896730211782869676699938084634253770622014629153445483018268643243047984468714561472891922127571449935123159233364937918000787401139889746043558983027223224570807609491751941471914802287083343003244411916956442501202390238245630396263165116444397732540591449932020925514868489629556772270168259311845551600415124106037040671666271532551167224991792308298926855376866738449748186382460070599375890302222935956073170258542687086539461291793865461331610509125426573734462967936786816232736012282634478922758844917024822866983783798680472245187671525878511202827895074728827472171581343384798821934330652091048087538543414198153685455151448037032691066197827422121642479321815479013781509919835579292090575909756678263026181202766016524809840752454186371915529023871233347859137395628671569196362820419301272690066324804048751279249407053309768807653475957393685635039816017720282826123199540074192657924747283316078804013930339696648937098126345668752869936447898184)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [170161387157165460799181430658956923906,37488107906035924112396,2466258269556516533790123365390,302267762492004611255800848,2228552016921805903403476587540,256318840042486368486102037,170161387176995477069626962895728022553,74445774203715786664649797383481398304,3723878398533872664338930373666,264782501767774641477981219,2505882025615091100518956274725,34978125583382422361127,2069166696128345225447508863867476994954282,3169263123504034417097611056174,223678285904736399758464048,2060175245436675758910058468403,243021246520722781740602421,4090301392622498481252409873462,34481304688683962324103680413307960,475123491568997776618755130,10142324010852117916111627854058561,3723878398533818590357076350042,1372183347169914197693878043653101008622687,1941294314267785817954644563040,1633553424954927371564205739463043518436451,32616690140372225660007,37192960029470452225129,290177470125147744106058860,11062509097488693951017125307846814380531061870,33945143977044304172157,37634745028553745437865,170161873895337137517181594068168873165,4017553956854797568,1393966066731850724624595826613430049707274,37488324131594596029710,2307798318193863386223118783760,4594082886394811666,37340443892473248224531,2387032527107626839289903060246,37045295993893917234457,1782829524102062568768185963802,37634745028553745962267,19960278086147424687357187027768604,305895129976440694243202333,272039746358481350119560478,297430878387744801109087519,276871021877967608932832544,291385954105702490733384995,2535609513881102575493447619876,309522645611327484350403878,459410555597559907776632103,308312390563164690628416808,259946208121428378947196203,279289021235282238562309420,291384329711228145885451567,264782796915679820830971184,2486073775323033812326495163697,2169124850849731419436969727282,2535609513437822187798076265779,132938216022352212992438592439810921782,3783298311641415384663353431351,3723878398533908750318340183352,2990941722028486155076035450169,9817805478959668766838805465535802,10304553583165017636569135665091899,19797929666752245540180834546455868,80427868161551126159978609706995717440,84415876746671973370733302711711667521,85080734143368688331677951454622815554,169496691514600756586147933799960253763,109617440305272269612466644128948348147298585482564,128617809089700860333219428829049656055407378109769,307103759765233473282512202,305890702577699229794440523,11329802254510920851355724480485219906368738730,3179183572322485750752964515243,691534197289090749127813928426111381804461,276871612173775768615228847,11107099728096437515142092565181158244455421363,691534197289090745501036469582223857685940,2139417916241367092773257385398,3169350170737839209475057128887,1393964742534457030535913208832298036368825,2505892904176598281485359748539,2535607094701207700931704886717,15173025228775276867791585988449738,10036369922031886179184752848145319424677254636,51427534969003022053863543638304804656178195349363050918188539,203561765705906850909410753418392021618554827730811463478069183111013134505471]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 39942512255981123318765984685882359960960348706580157206769851957051342752732833511590896444096325677009260631554109128249127534731690354135598072791448079289246049941166307771545489611604906482224257156131613723357130569041349700359255082969223359505149017931211855029182803917424834347172603992303976846561414454382422169924074055777771397516467312928778286084201824660616087534817300129106083259851633693727508451056547357950333995197723581647213631255844401525562174029764651784844423748789084072591219055984789916384450814684830713543850697082044176168734030355141066165548106246388538054956043571416593879654011424290407513359273313398375413504538225151892900614369367723853675047955850375197299515678352662863337557034784871376031532615000771050959238783245966877531197224262690636529656560767001547644766383897317644995120367072069092615759221129312227271498357305160155352944094457364612654289198148377307466273026881953061425659478693477842628783853109051116050295243313863206543706018230526761883673340256938152835534888053673160689285911571459887396049385418291293314198931068698216208061339173250369977130922681375959412300892707147084846818474513275917651083299163631984254071643565717486486452042229959760755910701726409031208772701686321943925121461735540429043623289966500671309205000249088483552066454112815429870898891912798979040712494203486350891764908661376357501615955755180719452643027699725712264683291644683731236194491399354756761544938453052255084909883800836598520718041908763231939472077686993186153691231384135224819247377429478243878160955928396847206734291962637422053454686221619202950124483653919760541675667942684852324288429751829974114654038275893344259609203424267511207593632642704592083100141760504302639169118794705307130383817368319035244618609663660140107883500567910301283196773043059890957943143571538504615134408016288297998042678831079254746844945358533450440229686467925031177690137832448772968035508463315150841380567971887055234275756282819125486925091115643534547490377738463993453021125622161702241359359962481204333484082001739103938840241163002802933326135770896140024500150832562331382585692583862640386727456283938804390291141033214687167229378367310572523422946927673425524297639779679304134115229421139081280025723800917857164414815988856889956863350611754255763439079883826453745293180231296698763327359744702714113416308438710037899709742359928909731579790788407922189428659016263027655426289382995077882405470029631672075788839758706621749635393169919626699481654579375679529973209105859049795649040591411780081910923179816485558716243494830404759674692587765950810171485265744584702535459493349100669829493944633966814550344019331226892887140991269553293460168189760535622756146701982952896470881388784624675918842864959720203133778796530215200760325525092747385618342443615766936837131880281794064617657644697020601283111914463166282077708728611611143603534041037642001659079067110800068356505318631641165714309528945939789493302659787799094990475334111928757112850395531629672811219738635722025207219429818385976976717501621430053145644743371672731715247277655519646561333854194059222702298184209724637063147150116903402345355265371183076546617594217001295283076582366421994065)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [691534862065506381993547226121776928298505,37488252056408372057614,2228535090779487476296339363346,280504588657422124186736147,35420883443539787683353,307102431599752552551945756,308311653576219420471170593,309522645611314299606603298,3783299521305050719057461843492,37340209683300512241190,37783489987422799664681,299840169314225702336861739,37634727005355649111599,3763488851832612035582506210865,309522350535486500937537075,37634727007558166058548,25962752096817538851017276697384501,309522645737434879845340726,33650104048291151484471,31288920806856328877624,37488252021223999968829,35421784130494945859135,270825949751560991858005569,163512407106055497606972960848680130114,24502408684908899884795727566804547,291385954105731089848112710,309521760077484977357624903,2535609513438380717723344639560,2535609513438434796092506740306,20771713132869729046109493878724184,280497946928776278099269209,213351478877943934578174558548930467424,273244834859060263306499681,309521760077504764539868781,309522350535468914121021039,309522350535444721643165297,8276074915343749957855447611545203,28558900518836120726630940724336245,10973219025011673613057445697631738572217095799,3486193907448908450652113344130,3723878398533872686337485444742,3644650234838854561046080099976,34683914569881133913738,33183804847997072886505027500447373,1812555803146926324958976579214,270822702007711306288633489,980081014338009270775059137010055346525842,3852687016578092112534046906003,4040853910519472292437958465172,3922011666748075786047642539669,3852687024548094490653291583126,3892301105805226659450063558295,32129119577628637827801841764046488,31885730681728368820354685453899417,980083673118519399100934949865848626615962,3892301105805226666045254276763,1053656457583983062156214042146859813224137335150679708,980083674092193914413082402358827340207773,75530502050499799250445957295689750719478672516471204815771297,8028948908656068092696797700184838027505505954,84415795379334564111387180996718663331,8028959799020063963227816162058742427321308837,56377825827973983311526,308303093241988962637878960,1388477019642057945423347517201267591616177,308312980876996044913448627,19392311138087768353205249578047158,297423351251339651318585016,2684071627462695511148518315705,33059159596418252838587,8028959806996405533222039638571026842432771772,32616690140372225726141,2416724952245188803124070225598,2535592586410618531096072558271,309522645683327902709421760,26043881727983313431868122499684036,1393966072005891241042884659340017000912588,365111831775401148487538382,6277775264040081273623600353196737925939616490073979623119,31436620943808122164948,6277664516926457055492878595940361943836057832910205392597,28558900509164714169720502517012185,156867484309427892955262775602414491361,475120244689819433395427048,169496042437884194769226565945495525102,473913090099949039000688367,47410361614598316194374061371507325014896887812799071567157023,10304672454430092307594128318240544,30992789678531565876379096182626081,1782833153240794741476779759401,304675871025422751274800938,1339513580353677819543912994924756400215851,33650104057087244506924,160191122354913103394498005236146902831,17201266161328360972485638054909758,168829156730813002631898220388966602560,696982703574217560394166525173456816281413,257528799204034895367739212,4413961343039824602679835324538999616962338868323808384848,302259054529800367040468819,1219691643868966260464509510757169528346455,1350403942564537838235371818403174439130974,36159244926871381771501860014790774467218607643753311563093855,538814737303128566913334122455995024167486479441794923,162183666145628870042725544627421124461,37783526016212301485935,12668358687956731286584220757447906304490608498,33207976850400554948467,35126762546024131368820,31731696813386354169717,37340155633507915405174,264782354121709476276443000,309522645052762382226626425,287751354254497071139166074,305891440447448977056438139,20771713132869729046107291097372540,20771653705709708188312410881922941,308303093242002159461668734,259946060457416992473519999,1257880076069948437562737530752,2535607094258377719380438390657,162184477422205975480976411516913457026,169496042942964940166221211503758546819,170161874024146974818928713785924261764,152878501950713003664266642183134254981,10304672454427731124352693495109510,1355841817540865734381935370868755934091143,10304702158946406058651975116920712,35049241881443711800614141754644361,76739923167067314047852628713477755262263891460169858136872842,18256159472129665618760878547146636,1372183347169597170183028954835075306657678,165506167970094457105011077802693891984,155537363788557407972016615822722733970,81853548186593037870064481060550849173017295067027,221259253493999756571613076,307093723817714255209830295,37488252056408374024089,155536227834967902260249052611381696413,309522350535431527503632286,3109852884902137712962876282783,9024387426292149115675112204876121785485072290073067558817,170161711725236720797323424810942470050,696982702600533162113296851814684260571044,1393966071762314178256939367953059848787877,1285060426521840917223159052494453521684395,3723878398533872721526152501165,286547594045664829887879086,259947093583189105867462579,2297839181240535336194228262836,30911660040108546434440618560198581,33797804220431612352439,766334372791054726305385355046892384112483712231544809,24340010752750362258767647353640939,124297666112550242085815860023155496944,1383056429903488014020452612157735198693361,69453555221710900357146732853992100081073001038063770742677701066050318817612593979576763787479259135]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 5330986767683308703512081518968988577775143372335213895458697882330850380965983968224909151358303368462860499132365096269832539448326602278915796663908717699711160995875358105430653326358279421521174184781929562582066539126082329524645175104875823671056592226812030947033902069642171404098729450469623568287358350381106954163978891504969077568476964315626373860905357830364136620848358879920353044558661298632004214453206552890602780833924978341240487080872113960669708532870860365010740027739164775624220652236702057417460449614419300315243699957710406514088117844915072421118857482733229791508347222071251936483815453976115170954278181521995471754483441730456700892237316944271288514855602370389255900970517420132969183217115959834303531291265226911497187352904154153353036838524177729120702321815457280373878653247534880791610122841420222809071772222189759524179961526793243133614059811986430470780283099772862652123079207454832072089482988804650453933294589040467900318207905677816269108193114819485237270449832644989575062854937336650792253012204731994487172839461638474209224444733851925462559905775917057453044519972436217869722535963302749405200084985910375285725683533589744861793336837054319826958620058266366018127524755548410342293245831999814689496909641137730464018363144306646406706234214662712397845473198225798824030701020669743837194528426237126754554695374243866944183068722978641844782814139586860030710220307895777493622254579656683830778284936805672737779498136713706514072417841433063806237467537494464426904288825124263895301790976516590828294013306533161741270609695133203539041976338092957825025408820589038932248112553222361577121022597839039748798275284055374598017175734546903903907886448286960349727341240529122119205825611871704729132395521393866044465801380118957394875278962623736598737476179128141647917901353828855522085234410980534547679691786216503097435276699046559836908143772998150162586208564759043123875831971618808406028893818569245242772518115870877697617870313463160582510970272596034628705906585040362339337495989238199641751053116344864391819581469604971210724681440676488984474411547208319342948424444006875708713814808413211343386774828879341150625271803292379294038064788059235865654435498337504252610955339385777360949349574709546130551884894218211879597152555231332452032291827961445826994800620597868081714086636524909433969003782863167199899362488807456962216614812874567714653389175753608694716796302746442998829977478201836061360552187119860163784924420927018523543673324168026526801303830175140143156838122395084421862268320425957167520377985541259963445892397063074910164123633793081302258156765789008149981518259957437393335248906328689230383467237059787957104368914358742618928466556165736930662783257319473584404096785137426211259588805577338572793981148167944330156814293698779199558532044027258259110991450615689294680340312479241590388463668306240130439439041824863954006258318698797808435557355700586146080754789112673385460437149047245722061232208696713744678737578588767675482422194420520317652925502245834412281303608123838710182119476012710511838695070305922621360750899937734874829732337189896078998274533333407311773762644605078276712138706036843462237987539834284797774070458806104667791763543242580047237684841633705564872496175450308036784985286235788076565884837449406253857001987622446409811766232239981916170752784035810103102086402951860630468458462274996617929855170271435849624479363510587172291310010594141807775499551284402321446954893739574656215614384003692377199654901861312592552530554637119348101594389608421446124938693766632102184445)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2297888753102674166295080212521,2535592586410618522291388586052,1881894954818214500703236724819,2416730996874286876269943756886,65772301927931174235626381543414872001402403690587,2416739461273719729719708129372,65771588238749276199666027033128690655446392051805,29856974723800339592255804840253585,85372997568586747105407244614388655111685842847815850432600214,296216534440894433933950063204316561585255524546951615234349144228,3783299521305122776650426030249,2268149173217211279009762252970,1306838495002627783661404677102453683689645,11329998275098845255014311244633284101275261157,309522350517465499452086503,766316469351374152280547427695780294746285958826465555,2367221851732320216593109096727,31288920815652421900568,156867484309427892955262709609704626457,119639120253725512585563374763796568348,15542744517408752065920930289675068037486180836935817415433966063571913717049163946270,305893801810840989211924767,7847137499391995821568665175163289572237127787910198630689,309522350427382513131165986,304675871025422751275325731,276876482852898320895088932,307102579173612755871209766,305893801810869588326652200,305893801954967175353211178,280497946928776286155479344,245252951014500257569193465950643165493,297423793991242609478179126,170161873380352871805903906315007826232,379619974628471217819818297,169491742517522153315650584847985547582,696978714916436845672630346131976739395904,1747775317240073450998956097206428638157125,276871612317904150830618950,2387034944959824514900972673354,766340951912530382145509490787014883848765945691937251,93547479481514711714296027606574806048242333784574,2535609508272229435201821972991]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1484741613240053079293235607350249251340981405660555243959984390200239253190399099867356603043075425098456483516028218483090918312054705643549995769884937992960983020287492336076189832911717362312082687949876560079284012674581598234992052859933378013209157226224524628461944726627764647265180605943231319252089733162972907660717821346841198112240343774422440402516582672311448118525811377391463005889340421357855808371718298583172849378952131424394463270378336464428503487547251721027758930388870506509250129551305651382515472821025768996607988820700460352354762234193664242537877490390633225417217228226122242851372649660351940721927854420372326152532188904911550940086851823788883619166473997799835650678251613537916902879556988837599246194650002523768957292989374503793251617589723429813402457059807025208483992377656688314195077954783528622988443774706162285111121803384138157562067799736653704363858012470379835455818890458550564942495286899004341200723332941076267852977728092045250789918183085032094830663870270860827776601230315287052211253451900534274687692251901017803719244580268289013097716211605535691659556366731935123145613606045960437359618705803250657419191300743458754962113417909671825164108498535867127825966258862575481842143639786458074775087772396066641712067564094867288139155916723800371507800170871763330124991755271068008867249740362094686628176173753407336777663456817265896331415414571312712167658679121148918523370202187177844407539916380173342819360519205343189058097638352428867045742062915505494612408235859853413435605076173697965035598412608468205896576844463351745911980355170012492386574130125555327703568048301464325183545568553033083647031978368000116007083132869385861978002457827171041079947768185162883191109953312873829677506180026938871934713591630987793598655685191846474066999265352542086640753012696760042701501324777491795850391191041891193812577712661521832179553132232377302243599994053014110522061447579894719635762905763724739958382687189790756521397867013839847148070145904864940415240696546629863918617371696043806538259450602458473005318307545314080149491166920232902599884242355103164393259674477718346494227813264729452786503225005111053713624704747362824011161219294427904885013143476955260970617457673148038071028649488097530979936765754682147478912267733933621378782120839766088593782529729846252940930732732654317603627661283081559928325209583297694964210355661140451069110031195778582110737780690537961588746861368144573247597259276091756225826881545382085824721076615723427541788946695854602182830856015274053181052295521588714221043192191415459957636018094141513393750020523868195997709640268600898999276842680402713828901633037514876825701145299501606313797301200141385097275798533435882223515753577390604434751817689416836720926546125739015932140182848444204461637049096211000585950974952640481252976054684430452493618011573371112989192148419189549108444765020379206603773271074757988746008030874011062382903873863122774742708882272946088656610678491547502850888880)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11151712103540825691087999020226725076443994634,31140950614475461433867,10973240797101630572086985925557503430237100580,93547479481510056414246764012086777806945074453062,20284846164661863190820631143324232,309522645521136743473453641,270825063190952745406732874,19960278077684647973487274431748683,421298987639054189374820644355597048418163545047104663171109919689,2971186667128732985183248456651,279289906697023172663286733,3723878399419406447471489752014,291385954213817473924832208,37783526022810445781970,83086648750900355681845256570205641684,170161711735166838512799811762556378070,2505867516734332337680407632855,10304662507381364878620179015965658,4413970327987229214680936858495308254376411291000605187051,287759176754980183470480364,1017791214406333026447228085247235521181757004784999408,226096285172231957805472753,231604941448699713735594306731977196351586214728306534279682585445565270498300,11374741344232655773419354573842470055923424255]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 567613178061561703894340893490662830241118217909512577188588525250281705334233186596008380870070297766538213263774866332065937517523379505372003198336078380822141000899675443808152911648797683151049115354715740100353280908633974876319769085837323987325492054733828875773941181748406107441909955245706521583139164382231361839345159503876793518747620950193627561651978439595480223907019833264104136197320967748299394626433415268328885655425351744545275978164444123131157425969921396882960255674364500791426939735088381838228662700910708337808408002647339622308663908659206866834222737837534133991623883723934955293867607353713502545504023892492677185452924072994145137535852337314528124925901314438886484537285349577917614336328720933703152951178102876418502993420588944118345711925648249455735270043149019651965348628194517135957366957353299028557212824472176837945443744094670967098481783047692255417763536502055019698078162915792798615299849042189641597135676883397289314412691522268072778796414704522700712855007425634126529720534648301777388548845353816229840910490925538413572988826777644266760711228778811637852835502997509008423627759172090139905304801766072472750469036944052160836723145225221362078931508493916756705115890781979197772017603698448993536066523345677986738721211338113614385627151410543515555294236906406164363581213927838069015651890824744083165542402862815260078618577744917606181897798805556636223181437539764537363745889032046704892116471120046653140797568188949020185337445757482920539434853825136871904237992589703512668399847685930575079372716419293307063874232294698324514076392631253198725981090323449575558023126281139679935757541465151557080928901578547613813735868493769613452117593469285167002239362209877890439578716886808338798947603057250555430930489595017856346559050191966919234167217724164757695006009396373257939112102818003073585305538446448983914456736983662155236738129699780642618573200155952616025225684900506398028602703410768431937870020111885711306896751605819578858686471302960688444971257754659200351723584059387193872575874371117135704957309385349943302220375799191751117073599928772463287141801557792566972967536144225842629755002004906524848435121920155577701138904751982614412246860270036084846667308129908171739884167139892222962647274832310020104282605293398555285178669293591554187877824882455208780961280641232061164871222046333776826352588286775187956521075900993757312789468940355988582997729431930859228052348669943423314578387672882000058453264092936191908916974526211898772225485125506403532094108329699543173196874236871068508780534828782202792775786713742460506298330636210313732487301734262842174039049114828980601310005795714741924539336585758585014950706322812628138664284914316273426229808962609818112291935689493999575136338336659256773500898031183398068560709601665597701481333289596823636043769)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [379621450331966111025306633,1393966072005782350677493492290494607793167,2228535090779595582482363751459,37634745028553745439780,2832676409492885720763023694887,309522350517454505678576680,34535439787401395215403,275661653156333624854223916,290170534095339424681729069,30107896891158667107374,166172485690399667443894345171471866928,470298708078380384830757941,763340122917422698547966471009646399148976526576753720,1361294976367178526699416910607175887789121,4050757427734017686340945747010,34978161645170424454211,34977837320018503048260,1306838495002627783660961901197088123165766,89161413392120901211078146585169426070022984965194,152878501950716634426276249187449969739,3763492480381300654498920668236,119639607180137822701957342467982629967,14604345177679506323814398453488720,473925486438058561535351890,479970115536131707408882771,493268299623959019535342676,470298709051281065215925334,475134412329739581914750039,3922011667190995828582112468056,3892301108609420022008972745817,14604384811106233513545798992403546,1125492186106738436973779757256653170577859535936560220,119640661905051292370212030625057512541,119640824184120654511830176707556908127,65773149476048716942665507265016394831538848799841,119639607239563780586081959359192439906,65773283362198311309103615147395362118160777976935,960868641677796382086126307522557662765745860432764009,34535439787402737392746,210377886208024209373011051,1897307680347748054921988560751351078794699809195212039515884073043706161807662188,3179184782133839126515875093613,696982703574227449403386313962003513515118,287758586387105632583097455,89893234766345910418460086647940982112835218087026,4413967333004820464806412834741556872298597994554668784777,3922011667781435754128893975694,1257883702847407281449993215120,51427510443087691939302789725767580433503666049640157871512726,18256020822845265476012883498507418,170161387038323221750205474529781357727,11419331907042225991016781113661318554004888737,25962752021863400093065534578924707,33059411797997385587876,3783299521305050683868794789029,24339961197672090489566135589969062,2387027691404276323179166309549,37783489987423336537262,309522350283216747520433327,276876482852898336198139056,308303683645916501410684081,280504588657459513487662258,3644649025913053013596536544436,1257893372483076767402978745525,169496042437884194769226565943616478390,28272087579186976774364539395993310101510447322527907841523474985653279927,8028959808327174744519808304988769243594955960,85080896313541645765783302704748043449,10973240797101630611707111811769702385456684218,538814737303063218740044235205023798017210355414998205,1328619227943772031500840377853984053304513,2268149173217211279009762811074,1383056430065777008668739147577054138604741,309522645737439278428789958,30505942512520507894598563736067271,34387865826016434920649,2535592586705640326683054873802,119639607239562571365114439550664711371,152877447324839575794140386461275004110,119638795695550515804795651717458959568,119638795695565026456982449139681991889,3783299521305122719464814517459,20284846164661568042922043758976212,170161711735151128233195573495237057749,30505942512520507678364206554193111,421286934304043304538198402462960561176021898233402858120843926765,199398803940728665715929290827566193904,33945864616759575321854,36454819997761696734465,35340392478133505314416730224684004150530913287633097032007719904273669381,309520579377813059704036615,305892030851352330064141576,36454369571821546249483,6277841113457852854785481640316583599488416555192026045714,11151407182623355852711282492927264405130452243,51427534963016345793524523459320282175468731734676429312105754,282920816586820935652875548,305893801954967175353212191,11017880409094862963076853492617828560568720678,164176939944598980289095992566406061431,3451289535869420516033783449202413210489388516233665711824363244658076,3451289535869420626780897073420544595562538854630513753792019367370191,1043088754617719897376079358939802416420304487699271376645050336974853564510284760248354774519,1043088755346368966643882577998497458760328364373096364379718204452086678486381957293097786875,14051832808924895339984291006391405680957694493939449090748597461557253139998106345707373771791871]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 469445319348322799386452610081208116442920521611085582867465201823148445387529216416779511146172700207024608537118799360425802413034799468975825592571505654156788374105686558688219758226063241051364044396303911958861269670673340621720653738361675309218174194802787082461302162542985056732004368612539916580768417725937027587972253059210195740508651373020411636849052445668186489308654761968523297211942423649563369718598699656533787980555470131494346731117845727778654986291156252749444280546405126228161942665247829272235545761957677427639277847379651205107310735573383635926353062971361619052471002465509452151797145266132550089690878483956079555810379608459840166301460241123341331799729809517660319953263109580936080924889803170587030854329902684416007368555716286880087578417172312243575881257744942763772660323453613338764434932689759179806342208486263563166531277780097437666611426960149604088005391360320894452770837905880680297889427759923561909383207573037877869301344668878023378087446283777311409482033053114670709222691499408588261248860064120520994663149862061555315837908942510740775361230436472547372604526458212107046417966207584731438453574048059800655723530338581431924029779959433398418904894519869075020487188954810956649651662859155268998377257955955662833788303960272209168493396430971592021798202304600792952807751570171184207380807487669113615262735431737499855740388937129626843512029596877387621816173662684027018939624292734620600179218647864625358334775685971388196032306894808195158266514684642063774700091644226162929805663810696933785469927450207290730808046428762239041933329401541760564333877297379900017454286482801698268432318876197238296594033496823839675012086533946703283755374180357533792873761562458927010054063339017242662327068542034700939266107320219713531229312430201252626741231081559264803121053433494255958605346476192978583549866341291360012774619762118691230206243437126795217643718665297891062025876019402652871647592201912456793223017493587703266310569120658938861949073937709206854139321356603907599469533746961595157353855738500230536210912126524415589732153501944701849541703863529796363026898179900549998807031283187625033998868679506983885080884939974752922176837026898508224299549085559219932692674360379454270505355508982896118512368325148456731441807498310604108635268806227229803661816186926123099739086713383555233052146978156324973904945303668737565701496037750045276562007117260226458427325214425745361054842188069835116598530920288286785796143751394508322295507602641936894633937324794843696335798373206498361199313469074000117271816515974413270969520455822161226224494887627325713737043836869681665518852767437783261883416908258465027922349351185561834991607830154494184498135573899251868511481727206340342026165504320070100214582654381504020165756963370783790347247600778388457818830437248914405572844731568018956413847454535928092199555207048101256600258309323130026046436463609047635701219272802249653715231011932408593922725738153053018954571638130856175567182224139103744742617359972593108144295982669918751100456356157306864937306918711152581440673678956283050316706425379281197111706741728608719370649558736701719512355084417601738926940617734707389114215051579402134356398027858721109373205539635267429345195914413957246640554988675213057548)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6277841114919399115386848648452459790599983625015755972202,272037974930653506043420267,34536232493508411924139,212686865177129276496447943445840830126,2080055731869835063316160683557780145872561,64482802996219971009234838749743340088702377796404595613540027,305893211515041628571705029,28272087579186976774364539396037922483603653141733592412224522581932154571,5709682305021128614982271691762444252172263116,20203548128917243413118398907424469,496999830599416669095117258164345222969091168989122576005582069471,64482802996219972035335932492493435635477141685019236147109613,301056475002658631892737781,20771039610068195556214159204556539,307100217990371321048604416,301056917670473209688497924,32174923050122514112265,270832296386538385075478282,309522645683349901532929804,20771653708128592628968845131521807,19148892559436278196873799185080083,28272977357815627448099477022618017910324536276078367192623702418826108692,257527765808051205059518231,2367227903445868810939030707992,31437053287174132047641,2693845784153945568554172948251,2832481768008691151386056269597,170161387176995477216498283570760654623,51426725805370768604207316898473354372511613378225610255408928,89162127092199141685646862813358008248322995167011,152211778572318248886776873872187334439,1246945478032118437290962357460078964645680,2693815559385141724338364522290,119638795695550515804687576325813870392,16949546449180739974310041690228444768930537278,281713513648315030308527935,153541249927301802122154667240429592384,20041140299283315804058654535720771,217629966953473944232959813,119639607190034087985493107804277972833,84416120086082913803378940003683934052,2060180081139954184440602861416,10385851615280202795499763614621551,18661797760682384618079236990312305,92082364671494876976240320940938712678578795749236,696973397761173752458366480077894745857909,736400263459455173857483371698236931030389776916815742,980096302082731856776733579482757625454475,1246945478032187793364790638654289115488153,1176157437789950729546460656189249169268635,169491823686779487982210296282384605091,2287990063768978781201242529700,628659074867773338128515669306277465867923028967201985541868625831,252695752202649001323536309,2515783127634328495344143966134,2367224277700688978851669876663,232139881090439204602027960,308311357419375963055726521,308311358410178876193513402,305893211623044438491275195,308311358338121282155585468,305893211514958047434383293,1393962082049659991217423545133577822019518,272039155612293426824486847,217632771164993860713193408,20771693301650584087723696843268033,156199705988202321730347541808031604674,20771713100229026938299085676486595,25680462072496139050948,170161711586566884215633483151437340613,170161873380352871805903906298364829638,1372183342301155329445571089260389067431879,169495961308245780162544870144142352328,11419370061867312168390581064741280720898105289,20771693325828362484128353133141962,20528066682575227219872208423362507,1263255766827695813455123735332400299155404,170160332352994812478332058976283926477,2287990063621350798596215807950,93547479416151250922976096068582690165468199034831,421298987246639548480302717960845561243797380174114535823731761104,20771713057915590234118936826879953,170161873380352871805903906298364829650,169491823686779487982408441460306878419,20771713129249887617071701519114196,89893234722787773367068593509514224226782166818773,1393966066731850724624596042845598407860182,305893211316799663830081495,20771515041914655804739211646083032,37488251812312495726553,170161711487537726734990824842781663194,170161711725219796573844707923795255259,281711300039026185162334172,20771693282307770973889630047969245,1339503607654837840175844933814708514463712,170161873746783122843936517932199845857,121638966623127652578965293071280512994,1225138159882001588865696750718576953532387,121638966712272634476972149322997702628,20771693327044077426245818195255270,20771713137714435128307309790142443,170161874024156651538598299407867453423,308308849310788272138166256,1393964742534358035231750112645102693916658,766334009289055006860246095602063998217043570708455412,6277865058700678884298894706463168398909266232239065178111]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4067145844412427405663256406610408875874040435067941215633014135912759711300083619007895627061193918485240694559089883641321115687915711390803484148258901889637901901945316884454627767607923308028333965747215007794256616449472047581033531024839073834809366210656547665164158585996006580947808859885561496135783353232006071684841406284899288964007449122289551567756844908857513879081437496575348652363790370142037007564203023802926445618028871428551781205262401471647463281485576758075308502844936226157524386327674228729631512943764290485000271003518963784744211831519999863964764689118997573192447095902279429748117791659227723019679747883910346666332962408758671203767355123688906609664276535602545654021892473060328307933715473203448753250576654715266945214094116565045838139819075521894031753444073145051830776180981438107130935087121764489541620139114437885395872726033405991603180915476148256944949695773538250725142314575364561273706137246971653969750864335515418445963409629217201073792435237594317454147890433284659417318739503963130249827868890752556477948144599208016263401862690884580270919354872418092000709725203094399959649715385353389006688749009871073351278010623984763646804078508482314421245428411243504701408006813660908119789321320328440981166877939791512544250362654139849549629145924517003550688819561397198915763471446158124902646827227750747483842534785529073583198811460223317144368163921821110523595980959631719077139294914980327543957712859144178431846402433649798447726970821181014052721631506696211715278157544462366107461744060783848027947334693352165508529981112906781149066089867962643208749958985813265896291880002070166048271784541495466503856180566730192747734110562862725162336259120605402791465931323476169398052192624020433952416089060278816548775355717532970895586685209401881495963256475355707825591833120708870131204132803595434615219196862998656211298186196100078681191752996714099671719414889213585249415542332528498587289685762053722725791303660932742676197159110358335048916833396558362230868728484555497372504833874932707104750287426613613287248237160579671703293543518509124860593677887634373417038801699100689613566698668777480541982786827064606915618710569448400730812970848409255787773226730847036372224180837860098980715972586104497468145753879457692341715998250078923687823738820678086445175792622699728314532265815079822971886197442457400271466197026366423183721923622464007447508129360353892559475189262260744629377579732717069555602195711178565198733765268209736954839782265910659588600365972503863151500972994217593992295698057605407056128597201123497970307708595402090058468538898917388713767820573757273801707137214374839341111930532857864783752893744812831453938194904424660807355141035424080913710039778096626638466781307053824377338398989642127352759926375188670923885313518695021024099153797584288141285477601489396842379680150034933284366480246897813041405928132737877362111629767791141211482095917793458308831854010446958358882717651415543774618857639955335287521125487071089237964599521641136535826796727095115862138900849973721397044223422823936641731212345262905366829664597601397472689085699000787667531014499023440939336910505197606880663177701238857511455598313853207726032371498527719309177641971816545115852135412160676773576374478752869399587098707470823427575057497066733)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [736399897370296768873580432945693437349658908778176515,136260474646092411353457227679739289604,20528096412484591191202863882313812,6130718568842404510864168475179460522307003806858438156376,6277865060162225144900260497624759014180977667814540091482,149552998032470897078332122884006879323,93547390327541225785480797438860161699198271103069,499305107032317927720132711,93547256441392959023673148169493593962146780815472,11419359170177657976449492925620627461947957367,15173054945381439290941269826216059,24339693802623604847426757378580721,15543226250495252541648073030415899654179732333757460872172884086547665148995099861364,421300394028616954268182894556846434315344928798578266740456595891,682505193825170655465526059864546514349521370063086019,8544987157869528653127501380190572253915941590170900029163919355696212524404288985552885222646245,1043089252669620196914978195812525129243597695507540361441084677792818749219546410929888338431]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1816643827097636978863175974082304908311116079094978177464668224149967856808484750561004729958094633630117250090943965783016750957685645367010486305524236414639532245260759382747335412345866988101488140010640637931911743456356658446007678202800706642291487336330988761648485000347809233890813685298692776421110754908143655879381284074555925672744091527808220872288684682580484320685641602816961845357297411037981923696648628869929683419875331399984683176549263405072968555657034289932520762446387164405518248405278061273004739146669014426207018936724561229296127706761975503954689369952886599161740548663100986378500468549810220044116121615506601424545633601213589869748719830540183906044036662986265473096022122153457032618687876167860739072969656851663722820096069352199801822355111484368559409792010871122607859516399624562268119866595947434604170467134148122407263678294925900885868170571190122403170226947345916979329476811630082519223507692163940250480176423299983532399595857399464455385620536264381442903186457292260267229011052570373847262196911727321735096983819992632026936556197381833216843038832632527133369233347987740280109066154476983290722372606242306281250139058864327675152480301930648354771419497305179098605358527983500987554810913092831773182773421088114269920098030881410031515636641722974820927551986527173125170523520244162340254403678331544188187251749557852584738100410465768940465893244195731763958888892567728664073096413475823825010005512726207367923543006766277005180806218250495499693774315856793717763788392228376009273659275775059893509294459869397371674946803072012833988809290905086432799458005835061380632779231279934605374655772497629632879453658042420455260802911720197969243624489323644276911821315953278901645264530901952052323963225768313618332941355001688177748883170143200865401154675634792255517282676053048541763090428349936709260499695529099215172805935368708542792795486944272441282135580199329462626214900879470287145038849510785376161144771500495836190669591115341041806444379686667180594426382179200487945955879221039865756007070803997143433325478230780727461717502623801949172500157876125602518001405301734640170198889422101894227937554615586781676522127087404761182352916345907847101134538514757202091800697396440209962325967582009049228980820735549557583079591328950115066866365119132054434125589049824403051638304407506759493259629217109088174467247669814025881857638499860559931329478542650700621921052166352295684791970361179729882327691181624079097317611703178726010721660831603211683331966336871655826803390931762864639486689689219919291913358522010184085956273343212377790948034193029000510504295704987864163795417861833210827130939333811982856096205810246394092185705963302134492163197128500358511050516601615302368671612099040056320832600322494719416771717877457426854167036702492029)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [682521272662747365462549354003300245291566817457742550,231607702430332681114831575422816721417891820731160469534487441382428721980334,54640307397296633764956562338345265728545440350325467825447858,2297839181240535307601554088883,766317930897634753647555533883172308808913227533427636,6277676489913423901880774932966830396739712356545180115893,89892565596960054794138236443566093411066253550518,1350392643720856141271557218945399378289597,20771713100228584216441316647248830,3451182565818722750775823893305353221294904260965883473509998278910914,28558900504329010891244407591281603,1393964742452772791356191221916161346544580,119642852583574821260037162762628998085,170161711725262114437713422582709625798,1393920872574276444597320961868064410051528,24339693802623604847426757379138505,5709682305019586834908311298464982609555137492,742368301960718329455202403403819741905355282194605014,68698918429723102753009106285299336938372232848355,1043088254076634259306441979770609689840423184633705419418974367894325116496177704613201290237,20527660606810713225158028286174207]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 567309234311820342039230810362772262000958224053920423350803263956407576407433757549390953556186677386304647982029681087970879289910172213428389202138270944731658409843298079861311941468762129628315911496195664382637148608185480772964418387463168544419884681530507980289122072160600716586919790843306938403987691620680122083767925279929611113601472900312803802306387344157353951841285903786325271041644055598057453398499117917963487899823363008364032374044035180138652849045772464681372068470627850597949851228839837581939571728668866110983309942187738770941783976503138765050510377198961493592537145175032693691051579120519960661105527276539370410354037161620379687952678919664026857324115530421469129765284899680948881395135857020393093228072519547467313873280748480103583532671230796983832883284574037977423770316015624078587776441528792293580985737834189299602291388044209676597564990420826031051998357756714332896890836600891844625018585620643644170198089596610174847020252117715524519755095890882477566559814837229204445156991707401043691211669540188354665472999307110105272074454056984613817627406186299994496897301282899312786929195667091035065594971479301285237856148284968546918969949907580641943639535413318435802052054512295988251675075789991679186267796660722707195352075703164867648185772373680888416913925490134972242723426671717732965895053685165764468601327185929458860289259027920444700011548243984231334458237454285940180170639109797493994368307664479813309764284228508578197919930666040581444343233492262551963461743213355591230846903413728954348389003674066354074414253846812370681793289149621340770212033608341763579738052449928076281856669090644890956168090446846189276556652524852961239304031505962435453439031001899941028018807501836392654480040426381248264800063418085046157224202191051492189235716820246487202954246255267597876303761169606551158845204835105517936909815018494219304742230076377880394586297744871304114200419696910451850892995488245762906654231190880369522313668096058774299166528517500160574296646079052813837774380704477270583456115437982544950817158685241930087898630522243419089734201873288200254587406126779923589259899243458491455961392626883704728139750888794526114804707497564029702715501759574761396181360576261643347607003125697049934687688101090742417130285033369051394065806851505778089289819749136465282056754675756183262813026563145263043865679042553265161355889786424903122483755973932829263738985631686637370161977356306059342748151101918668753124988307457927496463127155946776176150458248304580908263501120243262708363093344887664016470818744491070359432589094020713414928709435890557787547855089880598089699973615899921992247018768602755733947541499698982711678673407771480847225351020570295735037215404433049975589019477378455655883982231534417462601856329260611455291163966289743206395993236869638787749347404297757589107109323458163989709160)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [85080896392756504340557594810496361509,766316469351374152280303721867885679720042073724724265,20771693325834560644204519627564075,28272761586082584593997410346861511121809139781330294426844865646220453125,766317930897634753647555533809425915224925394715976968,3451243450491802533666476793433883747993457872451441505052184210744585,766317930897634753647555533809425915224925395521283342,51426725805370768604207316898229529595986574165698659019040015,3723869935610143257401710388496,10304583307029899939650846805992722,28272424613077719862650338431221283115441221480097928606063147241939313939,11419359170842434639710266528836493811069363476,42186924860731963786181063048314730493194255243088331973812189581911434518,421298786502082442637055023624448046048588688135041541946431415576,170161711735145083013585433627406771482,6277676489913423901880774933580851075700339792427034256668,51426725805370768604207308255894648963474785452076225748968733,766317930897634753647555533809425915224925395521283358,51426725805370768604207308250864165665323637413276377170814239,6277676489913423901880774932966817097522588840110276257056,51426725805370768604207308255894629146762750329074793965331745,6277676489913423901880774932966817097522588831313646167330,42186924860731963786181063048314735941034546900748157797933135341972006179,5149771101163569798117805547889981749657501876444591623977795469616420,3451189148037917379835218077550919835761802232787388908293217393222949,31585842472061657808681278043857219381609458209091774523146635651716785446,3451189148037917379835218077550921829603795910161198245989409304257831,4314012754481899964483128080192373863793841816618997466128600448017704,23193396553385430734980213611486998390930578828496204666559678305436289038040441857321,31585842472061657808681278043856881798238927957267494593479237084715099436,4314012754481899964483128080192373858763774534024437258644669445612845,766317930897634753647555533809427538664515668523525422,679644808899463466178606479704441653147400176148226160301819471152,1897366485656158757525399539845690875754361857148127547872666514471150530883134769,3451282942601178242611488512694265122377009624756426936531086486709570,3451189148037917379835218657528197981133376771115494101479411059434851,135287463322179566413014582906636094797206756324078998849135653707840067559961523915761039,788460147678507264798187797208383934180034224380415482154253513640442973763997845681330748331668791633313,28272141500726619175610111242470997852804397147460931423395376875992688098,28272141500726619175610111242471133976385232957275095162598161940982179326,3550928537904910879225421111114402998625489266005796472342646037055426333306063340831567347601028665296359845639876027903]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 205099480607795348485498195384082391598724759077607744511595745175250245496474985806160982871810411639569488579284428952280936200097686805287063538699178844659196896376900650308457043200139995810137492801914292272892856032116742882934686542513210107596078015065722042415886584747165664527142124877768818908798909953380337134090675882998986608866158202738181387110150181318269670766776835725398929360665252001785063234664800336319153939821573921657850359917526993813787868162506632954082395301787527908857869010072138929333732426900145110586469266905952875418005306890349909443146149143192808794029742818675502096394171813654921958056622952724320574576452600764969528886866472736389193728301109176503500196202743296349264856018119933588456218933753638104579976256259762807720608911896438043629469105424169172392837557185156209037545720220618429344966800189793334219909607327961937575072547088201621033146110927429168720872740786825012903341352517304590307740335536487599395720766829103558686826179083583277977986056258262897680954230978156407317390784379502379230429647218010453082750001830043482488718096783110905810153151783487138836094404650515692655533760558912787651181682112311936498607380765460681210579317580165875556540889707217663880405352227018586032328137754826851294897594644284204709781593974060337109256206962371452485846895600836053717113519375113652298095784053362259627579610167082726519091323527405510456625464687881695193460629143422825370252470266248961990891165750038073475234352485280726463283672719554058559557657522173316779110628662899537689022269363987529112376235397214680409076669976874075567004133662707468317056097163085623863896890665148992882028715364514982654041071774529343442966276990801266435975110681934151884876015323158459755209844610576728666253362707839847868051083063720797655104020220299164535172958673314113058976075415256135655353508174945460390210069916083509005055703345795259408384695508456669778671447439337971933420156560676422005763912492235306997264628251489127507545287132735818372658640101228934890487943276959243924699724731723702588654969114737738526438971024559638435776512050843263772197000892445620944262378941239078293961990174998382861548016901525885251909174794666324060199769634645643629226418078116363976076109522603722569113136896377220526732034793746771959774637647629562020141947917113434110574377816595572784668355575799567196442469708306195872584405201412548860656626199271223097247151373725810522385129707181794755319749468138340592791769646158268181621559251665862729204002829371628854134648710790860147437811807801065171451028392207096916861213463774482847069504822834588930508374731392155988298016098868836221552253657895234828645546976869602735759644258394199453457987464254635757313646753914798410242854666042464698321867035742274329494868472690200253308065738787117230186780804824662961712924015788170308326620256615114396650820632197413360837629701244675402038082827350274399274877)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [93544669299027679888617618873220936917105150699452]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 445 s11 9728 (Replay.Compact.unpack 445 9728 1645847744968449415507748389249873516623582432980194982000117597752258934289015622259535469479441025028653536931956198968430017781817719946892701679975083428027641906285060087925473452706766360458708116949599632991840698114446037370334776566296891993656012712293014865780091514303270695461385098140675185676080887710977798293776593332671915238676286201890247266787784528506326564788871821831128257438345661616767564711365270632197370007238326653609604052341711134264720491504799079641187656198881356408401090270855457028329465664873350868386030697420237378677122073498701188009604589727222409032705035683707511777930421148596369081561594879081660151790547740596501490040286118098766128327624733704264904793508429188254628865616831073758351421870188344389789137501974978280768540146241652855908313667598897706040027848632085469774170177022558670725832876064112981336953125304346093579464662469932886674074299730635155704144508487219265682527667548594569228278172251452127252607875951849971386145353841921261294616862018996873544566520197190972260410167365126725474828683690943434661641003174619192814579327372894024112855615183071715978949737255796337324985229991957454008179579264188831599485416548531026958283348609569990908009138176315978702941682148980807262596250931746185155601484197054190879362988949098376645374968064349549713538211490959354371869510505486271427162057900317225736860667224471532673624335903907029556580300092503893799027962912564606297710189544826706440348198161814486821276258628345324590245363242087515810461579594001405653547874074221586875297205381952074677227679251302840783296587763823023420663068041013832102283790980949035729797552582707837200250763210742230639000468806606490928473737868677712364496282705038456307601942775666377381419327509923431366047280402088890359315184454858406534948368481573745698686703871244492581821445364054548132030032680052700781127358721326395437508846952588788240821698566359925161805732243651709999008557623936477145894359564003579516914333131201928470045275458843302798686862448760828959436745422990074020132765156664672360599005323012221529937395448888069250797723035152181621989124798702585115601906579091745752280865546421739233869614779188401743994027578635134442601456729280652701887550924118032250306706443530736125546550621056909897527337942655378873274726207091884080806868353085270753250354809979928889914833344272816603152798896)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430450357491726226790773785902906032266803769644155282653184 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 10172
  rw [show get s12 10172 = 115792089237316195430450357491726226790773785902906032266803769644155282653184 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit3 : assign z 94 = false := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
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
  have choices : ∀ i : Nat, (115792089237316195430450357491726226790773785902906032266803769644155282653184 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=156 ∨ i=180 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430450357491726226790773785902906032266803769644155282653184 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430450357491726226790773785902906032266803769644155282653184 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430450357491726226790773785902906032266803769644155282653184 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=156 ∨ i.val=180 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
