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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (.fork (leaf 39033266823171) (leaf 39033669476355)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 79791760605869319544422404) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 92919001325701)))) (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 7379454313395251101828) (leaf 1138699))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217805837))) (.fork (.fork (leaf 112709673787525) (leaf 7527046286980775231620)) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 7674566190327676371080)) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))) (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 98416291111043))))) (.fork (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 98416693764227))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 46731190509587)))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019)))) (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 31338296188951) (leaf 48932092846103)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (leaf 119307280507029))) (.fork (.fork (leaf 88520954929289) (leaf 119307280507017)) (.fork (leaf 101715631349909) (leaf 119309428007061)))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (.fork (leaf 17044376608787) (leaf 50029859676187)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 8043492070650799079562) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 85835946946058649289785356)) (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)))) (.fork (.fork (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924)) (.fork (leaf 1302559) (leaf 86440483642843358226989070))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (leaf 86441664369572064459407374))))) (.fork (.fork (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))) (.fork (.fork (leaf 8191210140077751713934) (leaf 1318945)) (.fork (leaf 18144022470673) (leaf 35736342749213)))) (.fork (.fork (.fork (leaf 53328528793629) (leaf 35736342749209)) (.fork (leaf 53328528793625) (leaf 35736342749201))) (.fork (.fork (leaf 53330676293663) (leaf 18143888220177)) (.fork (leaf 35736342732825) (.fork (leaf 53328528777241) (leaf 35736342732817)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53330676293661) (leaf 35736342700049)) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425)))) (.fork (.fork (.fork (leaf 8265006124671490523280) (leaf 23641983311875)) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 55528357404707) (leaf 55528357404677))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 99517145063587)) (.fork (leaf 125905424130211) (leaf 125906229436579)))) (.fork (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349))) (.fork (.fork (leaf 125905424130181) (leaf 125906229502117)) (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 88859811120682653817520134)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 97318121824421)) (.fork (leaf 101716168335525) (leaf 92919941079177))) (.fork (.fork (leaf 128104447402149) (leaf 101716705222823)) (.fork (leaf 97318121824393) (leaf 128105521160359))))) (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400)) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 58827026571307)) (.fork (leaf 102816082649251) (leaf 129204361715875))) (.fork (.fork (leaf 129205167055019) (leaf 129205167022243)) (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 59927477723179)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390243469)) (.fork (leaf 130304007577765) (leaf 130304007577741)))) (.fork (.fork (.fork (leaf 8707709976289488486564) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 105015240155307)))))) (.fork (.fork (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 131403384971431) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)))) (.fork (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622125) (leaf 62125695688749))) (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 62126769446929)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 97318524493969)) (.fork (leaf 132503030849705) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030800529) (leaf 133602945179827)))) (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 101716973625493)) (.fork (leaf 134702322458773) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))) (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 66524816023577) (leaf 94300641405253634983526424))) (.fork (.fork (leaf 101717107974313) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 101717107875993)))) (.fork (.fork (.fork (leaf 136901614297257) (leaf 136901614297241)) (.fork (leaf 101716973658265) (leaf 136901614280873))) (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 105015911211163) (leaf 7010609527555859234970))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890))) (.fork (.fork (leaf 9224227823600260169882) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (.fork (leaf 68723570745373) (leaf 1564735)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216672799)) (.fork (leaf 69823216607263) (.fork (leaf 105015911309487) (leaf 105015911309471)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 96716463925156082222497824)))) (.fork (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228421268019740704))) (.fork (.fork (leaf 96718788228420168508112928) (leaf 1613893)) (.fork (leaf 97926090784102505085681668) (leaf 117111747322053))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (.fork (leaf 48933703852103) (leaf 57729796874311)) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385)))))) (.fork (.fork (.fork (.fork (leaf 119311039013063) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411)))) (.fork (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772278987))) (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 51132727140427)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59928820162635) (leaf 44535388921869)) (.fork (leaf 51132458688581) (leaf 59928551710789))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 59928551710733) (leaf 114912724082885)))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553310987325458780586000)) (.fork (leaf 132506252353741) (leaf 123709085556881)))) (.fork (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))) (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 1728595) (.fork (leaf 63228026200147) (leaf 63227623530515)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605092909203))) (.fork (.fork (leaf 1744981) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (leaf 121510599237843)))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))))) (.fork (.fork (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (leaf 119311441748167))) (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (.fork (leaf 53332287348821) (leaf 66526426882133)) (.fork (leaf 66526963769431) (.fork (leaf 66526426882073) (leaf 66526963769429)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 53332287332377) (leaf 66526426865689)) (.fork (leaf 66526963769369) (leaf 66526426767385))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 119311441764505) (leaf 136904298930391)))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))) (.fork (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 52233044189259) (leaf 104576584825608357357961242)))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 51133398294557)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68725718605853) (leaf 68725987057749)) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005)))) (.fork (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709))) (.fork (.fork (leaf 139103322218701) (leaf 139103053717709)) (.fork (leaf 8265136760400524181660) (.fork (leaf 9298167940976811278492) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825498701915) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)))) (.fork (.fork (.fork (leaf 123710025195679) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (leaf 53332690051105))) (.fork (.fork (leaf 53332690018337) (leaf 53332555800609)) (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (leaf 123710025212121))) (.fork (.fork (leaf 9445746397716005191888) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))))) (.fork (.fork (.fork (.fork (leaf 133606166798563) (leaf 133606435234019)) (.fork (leaf 133606032564387) (leaf 133606166782115))) (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 61029942616135)) (.fork (leaf 128108608643271) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191)))) (.fork (.fork (.fork (leaf 135805189808295) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 66528037642343) (leaf 66528037642341)) (.fork (leaf 62129454227529) (leaf 66527500738633))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)) (.fork (leaf 132506789404901) (leaf 136904835916005))) (.fork (.fork (leaf 128108608659625) (leaf 136905372803303)) (.fork (leaf 132506789404841) (leaf 136904835915945)))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 136904835670185) (leaf 9150666052579048063144)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040))) (.fork (.fork (leaf 1925227) (leaf 61030211084363)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)))) (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (leaf 138004750229707))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662957)) (.fork (leaf 68727060930605) (leaf 68726792429645)))) (.fork (.fork (.fork (leaf 68726792429613) (leaf 59930162339885)) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)))) (.fork (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (leaf 132507192058031))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742)))) (.fork (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (leaf 62129856946281))) (.fork (.fork (leaf 62129856946257) (leaf 62129856946225)) (.fork (leaf 62129856913457) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507192107241)) (.fork (leaf 132507191877809) (leaf 9445818464107210014928)))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))))) (.fork (.fork (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))) (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (.fork (leaf 16846315747) (leaf 16846315731)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846315699) (leaf 16309313747)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727597867123)) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (.fork (leaf 68727329415269) (leaf 68727329415253)) (.fork (leaf 64329148571733) (leaf 139104933028083))) (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))))) (.fork (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))) (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447)))) (.fork (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905641238745) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (leaf 9445854497302006923448))))) (.fork (.fork (.fork (.fork (leaf 9445854496202495295672) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068459))) (.fork (.fork (leaf 68727732068443) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467)))) (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788))) (.fork (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460)) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 9408965512754617893054) (leaf 70927023841401)))) (.fork (.fork (.fork (leaf 70927023841393) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023808625))) (.fork (.fork (leaf 70927023808609) (leaf 70927023808577)) (.fork (leaf 70927023743073) (.fork (leaf 70927023743041) (leaf 70927023611969)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590881)) (.fork (leaf 70926889590849) (leaf 70926889525345))) (.fork (.fork (leaf 70926889525313) (leaf 70926889394241)) (.fork (leaf 70926621089857) (leaf 70926620958785)))) (.fork (.fork (.fork (leaf 70926084087873) (leaf 3195139)) (.fork (leaf 3219847) (leaf 3227907))) (.fork (.fork (leaf 3252619) (leaf 3416479)) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3211529) (leaf 3375377))) (.fork (.fork (leaf 3457297) (leaf 3326231)) (.fork (leaf 3375385) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3473689) (leaf 3490073)) (.fork (leaf 3522841) (leaf 3391773))) (.fork (.fork (leaf 3440925) (leaf 3490077)) (.fork (leaf 3522845) (.fork (leaf 3359007) (leaf 3408159)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490079) (leaf 3522847)) (.fork (leaf 3178789) (leaf 3326247))) (.fork (.fork (leaf 3375405) (leaf 3391789)) (.fork (leaf 3440941) (leaf 3457325)))) (.fork (.fork (.fork (leaf 3359023) (leaf 3457327)) (.fork (leaf 3506479) (leaf 3522863))) (.fork (.fork (leaf 3359031) (leaf 3326265)) (.fork (leaf 3350935) (leaf 3375425))))) (.fork (.fork (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (leaf 3506497))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3227973)))) (.fork (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3342663) (leaf 3195211)) (.fork (leaf 3244363) (.fork (leaf 3260747) (leaf 3342667)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3391829) (leaf 3424597))) (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (.fork (leaf 3318163) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3490145))) (.fork (.fork (leaf 3514795) (leaf 3539297)) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (.fork (leaf 3178857) (leaf 3309929)) (.fork (leaf 3539307) (leaf 3211631))) (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3375473) (leaf 3408241)))) (.fork (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (leaf 3506545))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3375485) (leaf 3391869)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3441021)) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3473791)))))) (.fork (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (leaf 9663807495)))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (leaf 10603446279))) (.fork (.fork (leaf 10604306462) (leaf 11274616839)) (.fork (leaf 11275395112) (.fork (leaf 11677319175) (leaf 11678048302)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 647175) (leaf 1105999)) (.fork (leaf 1695879) (leaf 14227767303))) (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199)))) (.fork (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (leaf 17046683655))))) (.fork (.fork (.fork (.fork (leaf 17046757502) (leaf 9663807499)) (.fork (leaf 9664815120) (leaf 10200743947))) (.fork (.fork (leaf 10201686040) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843)))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 1138767))) (.fork (.fork (leaf 1695883) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 15033171979) (leaf 15033524320)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16107044875) (leaf 16107266160))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 16912449547) (leaf 16912572540)))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (.fork (leaf 92368640737296) (leaf 95667175669776)) (.fork (leaf 9664323600) (leaf 13892714512))))) (.fork (.fork (.fork (.fork (leaf 116557896908816) (leaf 123154966773776)) (.fork (leaf 125353990062096) (leaf 131951059927056))) (.fork (.fork (leaf 136349106503696) (leaf 138548129792016)) (.fork (leaf 139647641436176) (leaf 86871619387416)))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 10201194520) (leaf 13892780056))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 131951596797976) (leaf 136349643374616)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 95668115193886))) (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (leaf 123155906297886)))) (.fork (.fork (.fork (leaf 125354929586206) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 138549069316126))) (.fork (.fork (leaf 139648580960286) (leaf 95668786282536)) (.fork (leaf 11274936360) (leaf 13892911144))))) (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 11677589550)))) (.fork (.fork (.fork (leaf 13892960302) (leaf 116559910174766)) (.fork (leaf 123156980039726) (leaf 125356003328046))) (.fork (.fork (leaf 131953073193006) (leaf 136351119769646)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 14227767375)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15033172047)) (.fork (leaf 15034081376) (leaf 15301640271))) (.fork (.fork (leaf 15302516836) (leaf 16107044943)) (.fork (leaf 16107823216) (leaf 16643981391)))) (.fork (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 131955623329876) (leaf 136353669906516)))))) (.fork (.fork (.fork (.fork (leaf 138552693194836) (leaf 139652204838996)) (.fork (leaf 125359358771296) (leaf 131956428636256))) (.fork (.fork (leaf 136354475212896) (leaf 138553498501216)) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩⟩,⟨⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [10, 15, 27] (by decide)),(m.upC 11 0 [10, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 3] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),⟨(m.upC 12 0 [13, 14, 8] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.upC 13 0 [12, 9, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 47] (by decide)),(m.upC 15 0 [14, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 31] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 15 1 [13, 11, 7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 22, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 1 [18, 17, 23] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 23, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.upC 19 1 [17, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [31, 7, 55] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [22, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.sepC 40 (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 13] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.upC 47 0 [46, 45, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.upC 47 0 [45, 43, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),(m.upC 47 1 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 56, 16] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),(m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 39] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 0 [54, 51, 23] (by decide)),⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 1 [54, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [55, 47, 31] (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 1 (by decide)),(m.bitC 7 0 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 5 (by decide))⟩,⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 3 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨⟨(m.bitC 13 2 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩,⟨(m.bitC 17 0 (by decide)),(m.bitC 18 5 (by decide))⟩⟩,⟨⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩,⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩,⟨(m.bitC 22 4 (by decide)),(m.bitC 22 5 (by decide))⟩⟩,⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 27 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),(m.bitC 31 4 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 4 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.bitC 47 5 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩,⟨(m.bitC 52 5 (by decide)),(m.bitC 54 1 (by decide))⟩⟩,⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩,⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩,⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩,⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩,⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 1 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩,⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩,⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩,⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩,⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩,⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,151742536912909,310099059052558,327691245096975,362875617185808,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,50583172648985,59379265671194,332092513292315,340888606314524,464033908625438,340889143185439,464034445496352,393666775060513,464035519238178,94567933251619,94568470122532,367281180872741,376077273894950,499222576205863,376077810765864,499224186818601,19596021802,23354118187,27649085484,55572729902,57720213551,62015180848,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,195734815412280,230919187501113,178140479787066,230921334984763,230917037920316,459649822396477,477242008440894,477244156055617,512430675628098,477242006474819,512426378563652,398961164933269543421546566,55572860999,58794086472,63089053769,55033827402,63089119307,63089512524,63086891085,34536232497912903700559,204530908565584,239715280654417,178141553659986,204529834561619,239714206650452,169343313154133,239718501879894,239714204815447,459650896138328,486039175204953,521223547293786,521227842523227,486039173369948,21745864798,25503961184,29798928482,21206896740,56109797478,59867893864,64162861162,55570829420,208931102888045,195736424386670,477245766996079,490440443531376,543217001664625,477245765030002,472846644777075,543218612277364,490439904563317,208932176760950,490441517404279,486042933760120,486042931925113,490440980271226,490440978436219,481642737930364,34536448719079703908477,244119770468478,512434434576511,543221297156224,512434432610433,525628574109826,543222907768963,525628572143748,543220758188165,244120844341382,525630184984711,521231601340552,521231599505545,525629647851658,552019000922251,525629646016652,516831405510797,552017925083278,31947657359,33021399184,33021464721,31947067538,31946543251,31945494676,33020809365,33020285078,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,56645750948,302267762492004626020765861,274910391472294,266113224183975,266113223659688,274909317206185,274909316681898,257312835670187,556419732115628,547622564827309,547622564303022,547622563254447,556418657849520,556418657325233,556418656276658,538822176313523,538822175264948,538817880297653,279308438048950,266113761120439,266113760596152,279307900653753,279307900129466,279307899080891,560817778692284,547623101763773,547623101239486,547623100190911,560817241297088,560817240772801,560817239724226,543220758712515,543216463745220,279309511921861,274910928015558,274910927491271,279308974526664,279308974002377,560818852565194,556420268658891,556420268134604,556420267086029,560818315169998,560818314645711,560818313597136,552017925607633,552013630640338,4107749085576597716,25962752060549764190503218990452950,3723878398533908715133967536344,290175846595386507745562842,35421892403824187412701,2416744297419774144179768430814,295012731564574974149791968,309522645737434884140306663,295005647204103767823323370,25962752021863695240977312612389104,311907879299243541086212338,23909610725211147210995,2416152821,4026765559,6174249208,10469216505,36780085499,38390698237,40538181887,44833149185,3490025731,4026896645,7248122119,11543089417,37853958411,38390829325,41612054799,45907022097,402469848453394,411265941475603,398071264547092,398071264022805,411266478346518,402469311058199,402469310533912,411265404080409,411265403556122,391704363136410020340699419,31289353326164871090460,33650536567599693697309,394124871286943072905269534,33945864629959086248223,200133935993120,186939257491745,472847183614242,481643276636451,468448598135076,472846644646181,235322603573542,508035851194663,516831944216872,503637265715497,508035312226602,516831405248811,25962752060549764190503219527389485,2525699939344351588937154498862,26714110299565811962161,37635807919851809476915,257527913381994995692802357,2079965361398734984301899256119,3179184782133857213496648732986,110876397884,114094936381,4209126706414113260082641113406,461828554846805744978694464,473913975381508598435877185,2476177510334555939557612818754,295012731600610359648588101,2060145022143449308805405741382,2476152119350389026210031046984,2139382855178826834701491671369,116241895754,102822875467,696982703006230876627884922821027457634639,116243075408,3793203039553154290014651683153,2060145021258005580073207730514,291385511383846930658562388,36750364204313750999382,461828554846805749273661784,295010370147117758516138330,278084965896596592349352284,19797493857452180284986300823703905,33650536567599694778722,31288614639056880046436,102823137638,102286266728,113023684969,110874038634,297423793991242605182685548,308311653576219430940381550,28042366043830084112752,229723062631056051436032369,301057360662582140735721845,30550979072081988686200,309521760131563357258617209,102284431738,3773395991840173693419877044603,696981374102783336584288512231770890441084,15416443854579744614076152982016381,110337495422,478750269027835068952154495,3819501137640591745,696981373615926277934134157719443315626371,37783490022612003590534,295004909280271238586569096,301050571450086497807700361,308304126367774272855937418,2525627403204806843238224007563,2198811231504886504404969623948,113022505357,27747218134252147839375,2535609513438380717716632736144,37783417958417406103954,309521760131528172886528403,3783299521305122794240196153748,105505984919,20771653705709708188292620749050266,67797605706495997883648211980384342430,309522645683378482124132767,2535602259293131225968621687200,102283776417,680645826161727554313344698854611398824355,27009186215327559356836,105505788325,3723877189608053071708579172775,170161387157184808187556202357419348399,102823268784,461828407236833154376339890,3763492480381354750471275680181,309522645521242297663721914,10304702164991478401066422056653243,111948763580,301056475002715806500065727,309522645683343297752043968,3783299521305032704646872273345,10304702166201142054406405964435909,309522645683343295872209350,20771653702081897369456455469699533,37783526058004213338575,102286004689,111950074322,3793203041324257920268678074836,2535592586410618522293267632597,309522645737421677652578774,3525801946881099906468214346199,284130628156466261864092120,3525797111177821447951515521497,37634727005355653272026,301050276302176920407773659,114095002076,295012731672674566863458781,3723878399419406515654096589278,308303240906033340366393824,2357267556681259363553881133537,1881880445346907620353327534562,2535609513438380739706865816035,101211345380,3179184781248341435960600039910,309522645665377284733538791,2525695103050705262467712061929,1881881656486534708601947722218,302259054529800367040696811,2535609513438380752900200042989,34536232493505190302191,297430878405763610013012464,309522645611285703714247153,309522645665335495506235892,2535609513438380695724521132534,37783526084398935413240,24339961183164980636176186984206842,2436495720376259463441191571963,36749283289814641971711]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1323928719504324187584371695559808393245171717609909055868589032168004802871024285363777267658223997167045881697398645026337875251113052794411702976335298159341608757584424392064780372656352790328401471228207662951902898920032131654432989484712678289514202323729364965619736182921835416555687347543010904292609356856454280695342549740090941767553691115186792472874897405856039874215710830704183671343968865514391376641150604667308566679537358331440395917021667860033681559523063342026426231075445401550591275537191630219733168889688023861908933276034658797318917034566176870754225705167425626613362041542724504263275330972166486553252164916675733067786116538412247533189803250234652072138912976403281509457200313439981431329224141411459644850168950229416505203740772288143772949602057952965783007660004943071125919831326011194262266283100894958280511209725970006069798485455936438561572817232507861571788064168377313531338317414865222749417953919243529730313425057568997492151663237296175467890061173767665148522570645609418910792501999717923893424583745891642211551876523153213507801885918597355389958691193432041852551048705169231477886013641888031391550656484781242693373162475014678517817412758742115886018608165426330231925473484215580834523535371415248762485776424672453779354544825406892432081780337800379911945423091301210141985913745440640644784439943099476459614852255840141359121045331609025827844456921833822443804882940892207316645967471309720921253921945970019653546585003839913218209643470899795097479302674547288107116162370156661460252386400184308944934151865342606703637598996302029480697340225572168813176067923124262118939773661191211791864383688221880638242053103802232723674647350828671091894857829137067537139427059660341694807969673276608273049591389905210384489987572408339547018599901399362549981793700090811335607763378465738103567448260507982811052121714019442305456828175760404420560335445549490460847965732777240125301408116810502509725324339273362887995126877543251141861606511838606219962706090874745747349309455963663222017503987818529790301392483011593805949213391753713893157068496120144713202577512436251835723249139628828692341661523866096660624191704757200974049769033559760211331376088011710199292446958635082691638358632954153112306534322540527998126172405358037075246784364344872154432922358534364984403129224089413730711519491275062056858997603831101709754892153789202178138582676735546980232114298769799728737653834084694764309806587707559222859848640854303601919601507740078481967181972525130995409037676271390622094247411804775164327872370879455518467331526343431052163248695605384655451314398690224855309992344594076288569049881941454807503157182684578185497887309940302941794417356442809858357917726220744821262699501970421096435298026994349902506120609679614459803043339972561650071044208760707417870079526888964316609099971020931233581695814163553264077755327991445380339183910048660784494674967237428742913431808414857963392527793279900461305251374847158230490159581633324520995106189780941690223902876062583023337012467775585815701761560470956445508479706167255758477125084676250960650526735132735171282101139262174292412137905994775230966457264155292011235401621731099025224179150424684612349846638500644762778401961776426142667910710544435093374773099147779282193233097082587017372598873044421229629292188046085511050889700367262182630183214065846817969376433096354814949945043543244208130110414394288893391648848598458453636335200892617226018666595722662308603511263242641981216066566544074483905943281190671979404683444805191770654083537339121075768963855550953346174653259996900038322209073230998419957325909839616314893845704086259934196879567486197761205750608424011474343203413264325673205186894217321890332114837115428915208445860286435131220335217605891476518903368440054247713990302777579308011209917025194431842963210574035163880721144961875210139444252778165688555107793807847890038441146820417795580112823082737153610085668734812874332155315278834719735787951177997258980330308546452825935660518136833211426826768344848409118129889087151110773617754977983011286036503019090319732763780365447083653100567250599454937094007188944334034926930137401576790536994929713490974635568221429803632207038351538297800080561780816178776960413290482283532609335420942192476162)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [302259202175839138057359873,309522645611292299977789955,308303240906033336071000580,37634654943360616010246,2535609513438380711117683921415,309522645683349892941976072,19554471362786811105982609728344587,295011697718145550341771788,696981374102783336584288512231770889916942,37192671561568915329552,302266581756288516842918417,37192960000856571286036,309522645611314291016176151,37193104116044647141916,25962752060549764298607202233389598,36602664210315653419552,244588337076039802588686110225809773091,696982703330798953933988280747377105998376,30830530399284500837764638853993001,308312391481982579375968813,301058836456188620449813041,4594126867935236661,3773395991840173693417729036854,70456386216624323759461067773664432698,309521760131547963826410045,111946928702,86177124927,2535602259293131199580342620736,115170382408,94768239177,20771653682736427095553918586753613,37783526090996810486353,2436495720376259463445487063634,297423351269384840449135188,461828554846790351815905878,3367340786149004507199608328791,37783526090985535410779,3783298311641415349487571767900,30992789678531565876414272769593949,30992789678531565930457468298039902,30830520495764186554687255288386144,297423793991242607867564652,101210690157,696982703249649478249851455884525466817135,479958604479581744309408370,70457359891139638563532955323616924277,110873776759,86177714808,309522350067030755425423997,115168023166,4612246824929923712,309521760077465149905310338,3733781910583005487027845075587,20771693327045848601883083359392395,696982703574227489305465605738508566008460,308312981777792938081489549,37635861965243678429839,302259497341767518455141008,3783299521304960605267365434002,295005647204108173386584723,114097164948,253228318989209752806616308309103350432,696981374102783355927101626065835537732257,2535602259293131190784249074338,691534197451419366315262964140858274222757,1257898213499594034883698889384,195868859424670205243167401,168164137183839846872952371244856054450,162182611202807725444885243874862666438,227305210955793596409877191,3723877189608053071699988222664,27585315141253940271372237661835978,101209379531,276871759909884336914338509,3723878398533908688737902826192,3763492480676610742045980365521,3783299521305122734856098255571,102283252436,3773352469772257303688145933013,2436495720376259463445486867158,30550780918099388043993,19797682029174297879332137772880605,25962752021863695313052498836361950,301050571432061101766021855,102821303008,696982703330828645146361929322973008728804,301050276356220114594730734,4288379048182891887775764714313,3763492480381408725488492254026,31289353326164871648075,162182611182995848227326509919599760262,25962752089563983969367094224262067,213351479155282403686396023352931914683,25962752021863695313034906650448828,51428197057961413294014339084461734377014307049719770003706813,2050237874164552062214156882878,30506011840789780536712618435154879,25962752096817538850999688806536128,25962752096817538850997489246409665,421299790298810917872951878521055594947928498224092108222001746919,121360712734030546866944236881956826061503717301498150838457147462127404133730554940920831]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7447704685082463369308855193692981880885923677963212113095299431180513186740993917197677989544325509627942121749915736348911035421923063705142376819261640851714715437164033926338557658011612663163985153277580005626729922637683926228804973048164658670425569571864440096684891338431592696829376703986478367924486298350219101389579615132013882517975090494765152306007300772238052866215277340788695690077719550699640197587727791064925237859143389745115713951407782759193946612964551194078487864065943809899951204670419803244048714898294224949749882258988101280948111447112979439570885177082448836897204945778666569257346126440505095524861933527423726191263704910344576123454822865894213305642390226181309529792623030389660339421105135044680665514021622237267290071669801850856520656561169487043464443082537347751227918866923994402419696411161410948746557611469618049878231944966677965262526067058084965166830898212029216926105141172555708929189889758632633017898050846059209385591789197658808371843427579126129515793204547586415312427411329066926345516685724996393441948186019034879802183682553242084625917667650384127872648023485054878425811724377444090361989265755306960966388166038605424286690039415832051692751540520479078144702665687570861915105718678613853928038973109564294866432658705012921103793134917475312359082624368162030899519760882566070073025056348562815890154419147224049396377101580283180581747913774231823933662421238610547917295769901973830971260726748451039454902275586136961993820481555724697957386672230242927326360417198325959750117535418233285842964099714774729441663568289429437074827154606592875524380043745440053087240184454720739719545482948229642139859538833920376106307246406861689907519408254543798889419658547911488808454215817237490178164346520880940182585885475159219999649903973858712910046273527701626420081333612911580425732566323213440437444035567825884144291915301513952860419696129804181023286440710467861944173881871374029495582134053999975625602138270312327675512782532681662891852767208748822112996520976720764681500030998705210747107131399542102014745356650733720111220660366871272722834712372464459084549075502380665069695857415061918936302488722150355520305581644111298092822880375187581740736517775260868232361343953139323956738109451044284163097700931039662025948300434369898220314910904265857513436760795437790819859402225038623811025973910340122208173462307541562086429060327258036178219093425260290969369814122519422517409243377903188453228073279119871772827670035716767138185567397352660054648272676782905434291047486600762950034437548451746349343685790870772837488088502709052421869721120748400835175452649873608012714086839618312206948908753500642831202839627619022907801658551994019890008245650761916088347689549560854583521503063328782082086459873946772810807915224020172262951543502710761481713573980093837967091038888756490490862377661429698675686717058057761650100368308625673640598546015534976056559768561131769468208467193591212362644508729000801092678794343122037069241931612373461611714274644832287640486831037291737241545402680915723690059875658145190844409305785875808827974382460931846188032856109468126721152854966153288610283278143157136773089482)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453451,3179160593728676871368181158925,3763492480381408776077034001462,374776154674522877107835960,36749337333016075899967,2812779912781391136855169569856,93547345491898008045906082966160517431597688853569,257527470516024240295744578,3179141250915274771736566305864,2476177510334501825987165656139,305885979580639835958940751,305885979562621034839184466,114094019738,309522350517430315079472283,113020540061,86176994462,110873253039,295005647186089369313842370,302259497341767517918794976,276871759963934130317858022,2416716485041508486718147040497,249922448552422044946299815446302037237,309522350535497504375313655,305886274800611405442913528,93545338321383635807321785403474337887799145829734,162184314905398927747515689559831188845,2773151323824055724554484061565,3733781910583041515824864040319,2416686261748444168401519416705,116241765762,93545338321383635807321789030251796731686669948294,295005647150034184015812008,766323411528774744533579927342127453263219578672944578,766338758143400483734873978895162421785552906770879972,6277721387243722707219088063138298680484249656254610183679]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 179407084409565425268671464934110488628367321893862957216498331456555368988096419001784046116806561814590414771616354673948532728969996211964601214451445125718464786777784668378180829131263507472367094718879933961587328361046228627754755437980723001341617457813335185786186032494652176720961084021060734786763614157623213051394815835274957582192178637076825404579482857255432927762257203790777737378812750872080899098407106610105534385202359012648544821233057714178742063357308702352278199183827358733358484790156815532305290159908595415017449335412065777400972542847156730632120424052602753875180292258120494470643959925175444302474054305763267405875734347455824959393505738035510089817584386739126835707026507199780559572740598041801143558241387538634055604257830841099070610253383436052632579430708769929418235970289857451064589468813552358539281447656137049039590372321195933683225992975524352947259835750127266636578670183192535557218909227550408945826706772424707256572900069898574615475591626401561350225688627784566827589023774486311387897944157286216960084520951810335567717829106437013232974021958394214158029749133322460936867156019741013149218993945310397843596612930643834227352030166167252270200823670056087349145148712306265506289109735520119041771754654430561330977079586673353378077264892436859031229925778209459875547528657452681739559340027238034888851915705938916400129038240592389669406841628346410099923160480194378208301466736572919809051039195953905659554881727641379312002249554672628410236127190741333913753160245525223446283320073158632051475396558336449631271952805914286203948384969306030164293378878999454833269290680716537248912285570412509427704565582568631215267745724197495397533915093198809878266585543588118744096586501160697993145752798509536227427598373516174089916810086179667229880894047254386756449425042025015683262557819588977817034762451588714330441648919590488010920678644312720111867485668080593841463107176595974304573644718195157188202428298128914415066133402765889865646796890301213573174773857700528537572553761039068572430015800522308808566987212330000359118322674583852901998502100049409897940198792970224698013625247342027216535789804144362773412534704846017389563820739863839864640138988189232362297825522196466360681353614902652115459717172122011569913962630837548546170087082787003258146015128679313316280660316387361287413935598437348463047224405668322351804611552132767913271332857282573441318568817486055556909622213632664474395751185067772642958945750601873701068757380701989251451656808331043970410062657302905397743271914045905335346016675600301276025730198661086621138100645477985233970026098420187249309999173103107142770306795997415261201974726036247023510299661240181739242106877922518817935754165693564784680068054055564207473959813082140098288219114406427875545987237411374038418245647655905932595974047230832282019079357764362079439376553300543939372576471494678492485194760705834289919572693842736855403364)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [11419108681809525855385958064585360510053946897,36749283289818937464340,85080896313544063617944993504364598806,67797605706496000835523644320311875098,309522350535497500080346651,3451278015931227928228014525113691039389713046988617653621036067755550,34831632655246777521696,111949288993,2466271563903663596975080740386,285340734711801393967175222,696981374102783355927101626065837685216824,83086648750900355681845256572353123898,489630011036498777707058753,84415795448678549124482310457865508419,3723878399124258614864468776518,32470161148251430590024,99063207497,696973397761173752458366480077895551161931,1377629194593440915545604265296652741776972,30992789678531565876407676504610381,84415795448678549124518348053125011023,454574999821002989960435281,37192743583977506772566,3783299521304906568672933287511,26043881735241000870702729293338206,85080896283817780883480220993607145055,696971400267890731298734947268478200387170,696981374102783361978372380764608531011172,116241962598,85080734054267234404707669726008055407,2436495720376259463439580763762,19959772940113096557003625862895220,23909826915584906827382,302267467254038449236809336,295011108088938300936132217,29856974733472189105270564448540282,33649779844097590302332,35420667275173707650686,36601258895891119216256,20284846164662158320711406885869187,23909718829193849738888,11285538356791257764309948971861605870817875597,166172485690399667443894345174160053904,696982703574168056086794574960264980993681,34684040540910610683539,33059484033738884519573,3773371812585659403318149387931,1361288325845743537990507529104133618472604,4540129834176255646,23909772878986988361375,32321614270791040505505,85080896432399606458278514808098428580,24339961183164980600127593654916773,696970071039894946381681397786508253992614,3793203041324257852086071236263,696982703574187872805471228394173193688744,15416493386690639906371913330038444,25962752079892577412450068075026093,2436488466673677744489534002862,37191554706249824999088,34240472037204135483058,3793203037191682791817545258677,3763492480676610709047746139830,32026394321216353146552,25962752021863695313034906650318521,37486702611429177890491,470287197922664710911760061,459410703171527897864083135,20365421132186129965482570888615618,25962752021863695313052498836494019,10304702164986902995967419068749509,304684728561435151883966150,162181069680248259861680166990502434506,51428123567027524616826639811838996724463966853065776282113741,51428246145719072950213014470044330724575658196687519770121935,51428246196610387731380196067278723795635932532917824874518224,51428246193615405322445211258395430610839483155433376055203537,51427902914614251363340938988661348941582352557870006928316114,6277847121326288359397058041334975851659577481307077121747,6277865080258407881532116928214200269345323013406165210836,6277790239317188031322755824370365325745381717498521360085,51427902869707785519728867754000330937080751654152499584997078,51427510547859457323561002463471298576167521201908871641077463,51427927416582145507370027681699208965163813253621426645014232,51428246148714055359060886992995863682068296788503502722602713,51427510505950166497857830273664086190192013310950721371150042,51427657649470620292678408677169634359401111358033428510316251,421299991901754104888514410144942579925551992392420203692821321440,421299188604413393664236511529818582788208297064095565062167500513,6277847119135150940660630195186525388498785369898477328098,51427927416576663716585839295674437082863632453351921408710373,51428123567027525731869346914859387254960888185107325792458471,30108185147923100735209,32173968282603196323562,33945143970446965806827,34535439789602838222572,31583672463447323907821,309522645737445879256585967,31436639013189729228528,285340291935891636538873586,442483380261475680100226803,336094070185619924984600308,319167042423477278177629941,423142632894712303955416822,423138205676134613663028983,272040779628476411782600440,253902021312832249476519673,406215605402765844656953082,406213243949297436000261883,295005647186089374683272956,151133585431458815287269117,308303240906033340366493438,279289906697023172663088895,297423793973223807016081153,1257898213499540007081870235394,1257898213499503969488221247235,3763491271455481050856539723524,3783298311641415378067088447237,30911660032861337989466484223645446,35049271596843900279592537636476679,493256788495342665231177480,493257378863210619048630025,4278468280955347790035913348874,4090301392622498481251604567820,115168220941,113023031054,116242487055,475112864947218479671547665,475123491568991181428037395,106579531540,484794898125908214825686806,109799249687,109800363800,6277802213400281089371952912145332059097395949829098477337,6277802213400281089371952912145332057916804329111687173914,6277802213400281089371952912145332055850768992856217392923,6277802213400281089371952912145340521725707204822997833500,6277802213400281089371952912145332045815379917789962016541,6277802213400281089371952912145332057031360613573628696350,6277802213400281089371952912145332057326508518752981522207,6277802213400281089371952912145350193132264121856395482912,6277802213400281089371952912145332045815379917789961885473,6277802213400281089371952912145332047881775553013691094818,51427755732178026401038993591600141578230245237579242707785508,51427902899642627430884419170990398133612241119822564740208422,51428197138786473681545223973619610992977266805165100108781351,51427755732175102684135038256294560224499090162156087154579240,30255578934535570724649,34682797512225863112490,766316469351374152946378390081522901168751870122825517,766316469351374152946378370259975162767291921640363827,32470161148247404025653,1198451700629332496592531134265,2505892906980683546669371758394,2416677798529620899475105158972,295012731564541987458783037,35420883269812655396672,51426627722661536243193709330975890648812880459912215299790660,20528027078161834563482740957779785,24795342688717003560779,291385954105665107338073932,6277790239317188031322755824370378627176024435392324212560,295012731618624756815861585,2416750342639167902335458449234,249922448552422044946299815446302201683,35569448322215824234325,285340734711818994744170326,51427216203943845688647431434851304263828629257008719179192152,308303093296032159240263516,3819512132756707168,2416735833167861145145346496353,51427927428554767098790745975868780255527077296089095188944746,6277802208284311729420263229288166478318288980476034979691,26043881732822558899625518589286252,308312981777792936201656173,17201147286443001141712603029739374,28272707685934903221529326764301096337882566248077475453577765936429537135,25680461966938727683953,183777976401605026627983218,249913038346299138246847887147439757173,167502525477800362327216208234809530232,3451258266059571739237884338178884142299664332907866305945360460060538,302267467019820483630143356,1377629194593401295419422526826369738512256,99064256385,2416739461273719753907621894020,27156778182317086840710,1881891329073773311748234581896,162184639830051325739460439622682810249,3451258262443225490909341646081853323389849134877809990762961031829386,1742346751646820315132026670295464941623179,308312391481982578569746316,2436525944407211570107343935373,264782796933714012697237391,166172485670591416561271010844742588304,166172485977601756558102564550025910162,308303831273901288814614419,34978161647371867461524,2416739461273719729718365951893,295012731564508993519982486,28272923436276186159383548588863845348856013714289306548242684434145253272,2436488466673677744489534298009,696981374102476294813105850433238800832412,51428123567030448913549970308940779756912066932333529705387934,290175256011325970941253537,696981374102783355927101626065837685741474,166172485670591416561234960056685762469,218840368692951995351570346,257527913490109977001727916,309522645611320888086337453,3763492480676610673863373526958,443691420259010822885676975,31583672470044662273969,2416720116099134432646621960114,2387020430027524740010880538547,10304702164988673919436088834693045,2416745504574418062178744145846,2416730997464582686614689028023,279289906678997778231400379,51427510547860553449789000640659951339792058414173613590484924,36601637270827585771454,32173968282603196487615,34535493832798366832576,36306615475246240864194,6277811198713105625099844069586495813226670838793576028100,37783490024808610928582,122302606976214152304122268360259016648,309522350535433726526887881,305890702469599640033040330,84415876746691321939933853713387919308,37783526057994817869773,696981374021574484514277365536343177828303,51427731245174811469797212721330375693676338757722882515572689,2436553755900015493231129434066,421295371660634727674417847772456543797481144536405740712570558419,421295371660634732424833392429832252148307419110568738744706176980,5397395639021407137048467986849182812005930966,295011108088942715088803799,85080896432399607344587011642351163353,51427265279719383189961364998166790865921507547583546640996314,51427853722088845898412517148332614144616607215507882134902751,2535609513438380746312258525152,2436495720228595432264582240225,2238421686427551918456736684002,295012731672674566862411747,263883642161099218228120454721857394661,2535592584787124932802786138086,32911838036754411624423,2228535091959916952035344521192,2337507670653596706381431478250,2228552016921805888008971622380,2297893588806168727225953851373,309522645467177112707241966,5709682307679990442941291343284903423822796794,150914361829815886538814814214552921802668899178495]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 644455025579761897634472648809450725653241977862153732118584147156725987148069904518566405675121933133069636391102576101035623703668695512331021189229085110244379974784913822399933384156902568345751557029385685429729851699532525004407061559052553205854455784965874900670914825742117111668940972019915709216323635218519873997287557302268815458387124021078148849405082739082140344999810158841724049652063927671048947555445199210331881713540857704650348864880217532014166164510603037861644386068396982203788191914974576033211832161517318537634799035547707077344832239596187702459503142922113610858185644133424157493270094719055183866566076541890757325188425477777439442648349099583831075994111023123598621484851505328067803182715611894385529299245765129246838971040300615185894367702498808723272862679620246546799349460925553289678674959095926515507840308489247735439526917837304263357513758951522473331235551391029982594870154258510489298828209206469503355536477371123990871294690150839931620058598165751141269893534991029878513358430226470503041016080843620643884390914037949574721253945150757221754339338968041530426586997609045436274315676278393473455698394178010764630638793153496209192802745846517231001110368984031005186173457195862497876997342846639756918652696494633403560095453746535143723451915498193247793756845965157117803090807392937837827644005068392292091869454005835218374652052758435533061503003117594730035436895289217837489423200440435576024612788121585057812114951828041752692318457146636305146712356768916364959221690654689195953503478999215778982701671787160875608731397996393441794005508547084576023285274959351328746963659227241492058755670584355397091841297508581920725086522440638674164656896091604968983313917711874641287529784145668824676675384975921464537309611316775072371617880223511664750385353249867349138406246286142547136264669031759587888739372237185908598697524380136169310805054664690266096850016354454133116422823257669036054662863540869309541700096637550485122322599423698370980395374119116946949106326882265024585799816001067065316728045636776239208767078032020683625319763878347920592918382949958504830586251193533566386694467744596495238935263338006641478097488384030236252775642001932962835379903971099949465712069321840189512849661407536055634573638630120858303059931676041632612940358738821791521336666233892445977630836074421860778029168992251625464665426658990546660360830399745620260909609983313565249070078712950002372661027702595291964880276127207990480679688999997982957229201912144368872581856847850471226507748979466339156497717278478905407699574837042225812920429492872658747777166032586882144789248849661568269881088768244642897943728479780483963609577601115644105122261105104251816606285839456016701205024645172658627108209879433352046806732524150547184739366232646919609324182032389315971416804426875433129783410091836306976685228956506128113922262194104056567347396411690960704652007822737118017154364241591036631516334407088718597415143649051329384542991652999497363411670424941202763325998527962444507994743369812297450868058115881261143835362387162571917684628809481579478393781327821653566613552376076955071795275458957916031528704442233282688321437322184963088307284050132270990350103591193488949606438315534057151981310541510879110808040305783447286715775400472122956564855769291936534276718217129437734202692984835790793609451466358058000891428620807631753403081516059637592560130013588462286175200548957077546447299118670686545332366861687802632959869993270597278920329599938010762225343386436792443733571488214612904938105319366957266713361529812666589944412799591195619935443903620425946937678714818647305172199636676698584718426098081892151428242726435889691207434293117514022613225805429749571353868501281089695473526339262545775357141461290916875233779064593509098936374633250339850133985821653193938011705351625318320143946214971605459693469696381)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [421298786673733906700839322520582849202047154263561734579632904203,51426627722661536243128373122685165920564671163280856468854799,36455018197933184129041,256315592694814884812986386,766338027080371385503986153071256190591824291978713108,2436495720228595419067758450711,297428959638095568348846110,696982703574217583366856150860193460918303,10304662541236600580203819610642486,2357267556533577324573147830327,309522645611320887280113720,302259202175839141010315322,20447154954256206821151155791468605,2535592586705766480249178593342,23041728512206245164304390127392835,25962752060549764262578405214033989,28042438110221288937543,3451284597949432654198258897862554437450488735595653959089742628689995,290166990302589734903617612,2535592586705766480255890495565,231612340929677324150737570374852028772976510301708023030448412465608610715727,168822178809387606603971444087015479377,309522645467177111901935698,28272734691964135431825053281602999153578613750162321407067826571950594131,295009779833293012843763796,33208084954392925542486,3763492480381156550297638574167,51427510505948704862416028179562143656144987392040896402724952,28272653800597164623998058202476797589216036730570362917697633771517286491,285340734711810198651148380,259947093583189105867266142,2436561009897618968197820127328,276876482852898333780482145,461828554846816746537982051,275668145689535280325761124,3451291176753270920036671372352184434776213108244902997086585872095335,30992789678531565876414268742539368,304684728399065841694840939,28272680742443281644104586405787310721642661051024565660771424771347748974,301058541308287839143499888,309522350427382521721100401,307098446706524521676904564,229723062631075845329590391,34093618750726335109244,305895130084535885419649150,51428221706615114286513347311676102439931693684136386503809152,3892234614885201898028365322370,421299188604440318543481031596939469766869981504219283970038077573,4143813095423580294,20284687688992545070144558971295879,461828407020607583086942344,273244834714925284021344393,3451282953047379040826079356674007563753565546866645442913318338467981,421299188604392428057828972570115771551020925205369590849502877838,168167626213903181131345639724951935121,85080734004727866412416634278225385619,3423140386208716951,304682365954746121257392281,309521759915285021760067739,3763488853161210035830299433117,20284846164660239733233553696692382,20040902584573217726409714872490147,85080571794990405781694210867874371752,10304672454430092956116870290118825,51427657673417324620345252991937010343457408635095883226978474,51428123599958080668810741864886060188795613729291520862754988,309521759573011450078992557,222466703393909317098969263,20365421138231644363140675460995251,23204334450932379557535878146889909,74445774203715787254945616538280204470,6277856102254028163757078647963405177489174928007837423800,493260478438632557954406586,3451292827280049097917650307106787661565069120952399931715559709644988,696982703330798934589699265315005591984317,35273309543754053523646,274454203490631046900324544,84416120135610186781242953051734481089,3763492480676610709049088317634,3763492480381408725489834432707,10304702164983951444838244588394692,309522350535433719815772357,3723877189608053051911195859143,421299188334649276757036355127728757824626807462772788843869280456,3451282953449383286085315023030150505764578764479476566908033829869769,309521760167585557207357642,421299188677952214019391637771316428854235766019069068714315782349,299849025120701881922099406,295009779797257610433042640,33059303711606328694994,2297859734160186512994514540755,28272882986471908321575609546584631297921339223408760893978163903449700565,301058836456188616423282902,3451269787403884335240650467167761775284032887543315682548323489585371,270830820106540948193810653,19797493857452180447155474391046370,3763491271455481086042254514405,696941492232277942986023552320022304397543,1852179558909884590149457942765,696981374102783336583550101968689448753390,309522350535497504375314671,51428221706615112234839341870369688521366096605340529161312498,4080405121582948001592711846131,305895129976429699126925556,51426627722661536243128371128761953473093426578494684306249974,3763492480381156539303864473847,305885979526585640750291192,308303093296051953671117049,2387032521352242679496432883963,20528215254729396253992505972136189,297423351251352848142473470,309521760131583148199024897,20771713134087214659384079620970757,37635789863667294771465,34536394557122156009738,36306507388855183972620,51428123614927877768822088450970502652031912256983049092110607,23041728506159402168703226862934289,2436557382677474330519436204306,24339961183164980600127596876306707,297423794045288006176938260,421299188653489155317249230686087945788830777655813826492823935255,421299188604281680944249366820820983424155896224349229908440815900,51428123608921103630884369437672333742443794936419284123818269,421295371758705467574056713826045834707465783709659386345876789534,2228552017806835285576793921824,25962742176372263129407868882032930,388084079850313365321619748,3451282953449383271106019321998569155915634651913513089444520861276455,51428123608934622565652950088411584367161529297072463052445993,34979170576848733149482,20203657036208627144682502389766444,2812866950717478447735753808173,2476144861367676229619079420206,2003805897119490486601946643012169627081009,272040631477986096472168757,14273783760234443714961346295782053087946742073,212694653870081251430629978591428778298,2476106174708268757174098663739,25680714304861597833533,51428123576005894550359709164093912322439135651959560909789503,2436525943521749829172438276416,302267762492004611255802177,35049241881443712377145271124760898,305893063778893483495561540,281713809660803582755346758,4413800345921788235,2228552016921805903403476588877,170161387176995477069626962895728023889,28272653800597164623995064315391470665787180741308692722559667096838379859,295005647204103770776639828,421292960346241178124106414785871140490428161533003998338571213142,74445774203715786664649797383481399640,257528356446190115056556377,3723878398533872664338930375003,51428221679674157765740969290258986625703746254185554387048797,2436545286334863663240038783326,28272842526813486525545668589458919704261154537922257022852932644501363039,281709381649664939238496609,307104349142302925967628642,2525695103493445145635467237731,3169263123504034417097611057509,2535602259293131190783443769702,308312833285020260097530215,256314707251099346485909864,33060384707474399074666,30831481242412103922122629107849579,13630789516704225927292148277975405,470294576908542163070753135,3644650234838800546445638769009,51427902914614249490072895135599920146840020922958637410720115,1897347484209774618400334596507283197030081425324164353227051546518073320967772540,2268149173217337386396398393725,243021246520722781740603775,308312391481989175639513487,23041728536384761268359998252161424,4090301392622498481252409874833,1034583358044311657611519524814524665928176,2476177510334736138526879455729,1822468997523502718130885728756,421299791108040399544173110465822807704227980577592642052197095925,85080734004727865674042408792043952630,315254232030235928160284626331131275216380126711436828165693227269080815203472051626530058957102308382706232659450367]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 303046808285631863622160422986987755710594437332689082985864153452727527629210226332484805586866428662956789555361236682290541911643367050553576601608158609342100883857489440800021618375077712145827858472241207637421512356440806759446670107011119175947099554569301670982227077192482832635374247344665551791555242994095957910563612558811852065576925356264860427135610211835962571930339311199628192496825933407346044321185325841225954537202912287465764743955029341438525287021993709051539471803752817550351726765391954365070058211676760167113515872680275001777986492287077237385316555084973687242608085334356999617709270138331026425476740911199593342390958949477771692672436315702006633816494281626965136199939701915773456639932580886822370393999029203113049975672287977439416360744878160617166111475744249592560338927338910601498433977751857262542103381064087834396888494175915297424582771977663733520759604884619049057230975208588986070921881769700092043514566645555990024697601370315648963926326312077556753148139321673205964718817910042048889973092682008057918363788883534760231859357802826874743178051608552094630527728424645045886772578604993670822067275702773535952379666003896311535070880973357681490876188779475885673947154384161987462985392725516137830175677931943908733630355345775022252014059692603993959376718631737440599444771098447248245881061197482135879918868122408530509249500285118643727260616448906939115110266097784699480266500564281039203649952496712750205470357758668124802445910715952962234758571915010674855172617278735439605173125062603846864057436538446230003550239322028960146472284300850232191689139033092090439628237645932483494886460004583450922944272239164745417069402031470305734372181592313656049089374652019083870527708378024265899074770921912408616872973502261126440218757540122930775638838691571150769911700093132271859964512752905931135238237615791637007470628426386678534572127499242869037922852599686034701825082300513741765492169802964913428347999020015919609950966625435623048458659919801459940654715506605425249016958427877571537261432273409163307507593452258239543589943847252632458837073821335692818199269861610804130822565771038148739404643621090875806301258093205090634457203080657559902058322843421053056861058436284059101714749881439383090874721846984262220305946102488474646337627022942986241942609625729580638806635062908374800943439016759275876540707128456833434362120840777149037432471907274931786278195654675743859310130042591902777905106842175478434941883733643099081075720108841423156044028539868700843364182790380113987546185271780665460661903448967931958084720807750103513337301032957712907263687447018925831269273515233321085759686265602755515354622634884820770557800608982050702355938321333013651300431108742984314767251855347635490101909425721715565750124168942101807397556294270037180144557541580270401976688304286121540808679071405048635473201427276227955023015709700828331814605871857556961919007919022834492433175461482024282402352980571026315715709357953961929085109057553459671685132471564095369006528854407384354831434859242418871633301120699546166873220664124429159194106372533553560997994979190721814127740314533697586446035126549737521696594787163662457675176507413680141799461366710778951068691422668209337474017746073418150543788555987143749017903900261123256611560965990041245690951298342426408620506382300662936050485329990724188853376750575073457632453385394360508541597880452849400234887574748995831553028107805544711660349861630045371853960593309981740877)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10142324010852117916111627854060110,3723878398533818590357076351583,3451287890364691627163258346601267274758771348052871196295397219670799,33797822254624552360721,276871759909884328860097298,273244834714931881091111699,299847400960540079474613013,37634654943364911504150,36602663981589582617368,362693684952237913229597466,32616690140372225563419,32616690140372225661724,5709682301696517132684382637595283649372756770,37192960029470452226852,35422018535405181606694,30698553024673011178280,51428123573016758326608679970637825918326157806008264876268330,299846662153929443692813101,6277820180004570578200722650568488724374497154465446927150,3451278015730385069889943515441314222663847009444290402013314441714479,33945143977044304173886,37634745028553745439594,766340951867705663192353561239460712334835413962103694,4017553956854799297,93547479192922694747143355903482540805774010915787,37488324131594596031439,307089591747032948176329681,766339488760414677995149341888373177316504943194971090,4594082886394813395,6277799224630012567050646981811529082383413800487497931733,35421856179289668885462,6277664516926457060928756241284145977339963045456026442713,37783417916627104865242,37783417958408547638235,37340443892473248226268,31436639006588096060383,309522349994931395518700512,51426627722661536243128371128031737209760395028021587294985185,37634745028553745964002,421298585929104971707521162777037785560079987810973178639858703331,276876482798848542256012260,295004614078322860752018405,51428074545133533532817300112375697425275217371186414360632294,297430878387744801109089255,766340220849278055358445832239862315658004139611167723,272040041236183747312163820,309522645611327484350405613,459410555597559907776633838,308312390563164690628418543,259946208121428378947197938,279289021235282238562311155,291384329711228145885453302,264782796915679820830972919,1881896165367509754192568359928,2436495720228649453464509324281,6277847120231990792505160363779818158824627481412469955578,2535609513437822187798076267515,2971186667866548685143282326524,1328587323064012395982484063989364597988349,3451202312476134992451040859597982045313789445839613951972027550047231]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1970489307573363390754768285152738685020939548795632788043030027981699837721875471192290562319032781968593203208582516589393927314692979593427164157842888999580018518267616829476140280853583518143254285077806433078213437318038049106941669097082044515658412901533235575437835007312976021716589866816734292702356419881071084584408719753324039802316069500680766873229389527951079784960358780135227921824010573814422419759464512253433180144713155268646439113860295411860778221209327394621654516804455844866497912698150462247781156763823030034241477959063204051863743185050618437161141399489698268257890638783812527967631192931087762175807228606912690590475209781499831536114729026760073132152309920826798152367931541905716235887570655149988763757896789662267143546078153617561659632645770705727176207473383308117432177852557503021523380320211060476672171377901878103457765320868215471616159038272912740007110808453071113348217713023419643565223798476793845874383152686836459422348590529771292448341769451649075386223811143631446150838707445057121858450965597350865404736556788704870228801099070548401010673995841116643886581482664985577438601148997928910406599594484656300904571935649072891356571700311356942038061145896517888434577153797274000541422293777383409201567868638567896385336001113558503902869767444978173359122471834392936197521287618208466312885824057123791843981958056146904505887961471096231489131132879304755961242246127949916996639817531083672437839562497500022401402081803775910438194090614728416859798872106656730100503175161475841531842348896617008533314968635634713070715620316232044838229525582779764084187209209988289296040642736280070037666161735509501065610196546891847851717924232212003238204814130239440715938921323891700101681287128431013788238345315479950342677633481326636987317702111253149389278813928650995925138295418101824909897187924426773765085455479679748142444323164159863142866884144525513450477227520356804130499250018982923468789569701708904649870952656469560837360250435440180709012720511815750272715947484131454984369588031468077029334500017825351056197297463884418794864783094149016860690302018045542819431161079693822920386324333069920849132151735553899264014783613308503772400843784056914634058199122563786404971932844040336023307882565631803916596316988363020346628824127041152124465978241737828934818157452032419993300132585486042828627483493943325503142917106141370893383955407750590866912818073852649472487248253185916042521639072813420125904101799216389280111562811371051684216000435520980517787879495702147099686396233928626142879540832130265060987086001339155074051418618629068743038119967223962811932781980981232649820136205774701206601718217952717070801587820494305590949726140278688345179542309076141602023703979871312927066040035467047087146501144504602892165482554647047371644368782699591701884953206695047371321785600178651155732336438530376820730427804249467072148336012543413013417726695795722503784689557236558492056895370497087753725960937838987720994843053284344)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [421289344784684447320639086299966917635357037010533263605677071360,3783298311641415384663353433089,2812711000024906160493820419074,29856964834787577992600495460948995,19797890003100454939208970683390980,10304553583165017636569135665093637,10304702164990592434862950156377094,10142324032618538864017868066003975,10304702164991478743359784409111561,20608176124192823071773857920719882,3451254973442783403821360645237708828325520147830145932349657851010059,9087618921352024811390322480585740,421297580293118423086613313698875549431896996724327600793467132943,84415876746671973370733302711711669264,85080896432395979681468193672747457553,166172891338591740477356867314714221586,85080734143368688331677951454622817299,28272990836142251483244322821343663372909087944075471516905668574295530517,166173297363152648434486575964558793751,6277862065545325630610382433636563995390439684894853340278,3179183572322485750752964516983,691534197289090749127813928426111381806201,305886274800611405442391163,696982703574217560389443564147258583030910,276871612173769171545463935,168167138980461187320175119839310126210,19797493857452180447151076344536198,51428221667698613349451550778497993106427703782745560541207688,691534197289090745501036469582223857687689,20527680415060857978788814892833930,6277859094678006177915244812560163765057421524119040466062,2535607094701207700931704888464,2535607095586705494857716997265,421294366466072756665250154929510830478418717429196221663486418137,37488107697126567353565,37488324114002409987298,37488252056408372059363,1355809912417677567120945262318705007926501,461847149182795861154798823,696982703574088819461061451322748981091560,2416730997464690779602815687913,28272909901989952424542841075415550388503549226008434730067457034075151594,51427633159473885881626231375382405100260075014700036390821099,51427534963016345793529978611258412096252190094593391296519404,421290148204663724891124265356858875404268981660651938692589329645,10304702164991035156725125017771246,51427534963016345793529978611258412096252190094593391296519408,19797890041790804217986280237178099,2476177510334213595615309438196,2476177510334213606610425715957,34536502762275232357622,35420883443539787685115,51428221643750082144748932535762868830541623948435756082437373,2535607095586795531661597351166,1822466577016127052733388954879,6277799219878838797056521232382832943622553066242806029568,3451230285651850412980524546566251643053861693522858104914305038064898,308311653576219420471172356,37783489987422799666441,2535609513438380704520614157578,285340734711847580704873739,36602663981590121454861,3763488851832612035582506212623,309522350535486500937538833,3763492480381246611295070231826,2436525943521749829174854393107,276871169560024181851692308,309522645737445878182714646,295005647258153567937764631,37634727007558166060312,25962752096817538851017276697386265,309522645737434879845342490,163513705120849009428325977458597371163,124297666122463434249413908153408691484,32322569069099636366621,33059411971728812842274,37488252021223999970599,22433835080338885352745,35421784130494945860907,20284846164660830155138099798449452,421286934304043304904242866840684535625974463901427773004667854126,307103760629918017554521392,37486918810581583502643,23319422911065019686197,163512407106055497606972960848680131894,290175847388020042164215096,308312981777786339131891001,291385954105731089848114492,309522645665377289028508989,421299188653489155317249236131936018204041477594787288430989450560,309521760077484977357626689,85080734143406172115689785660422921548,85080896432393562271902303833058975055,252572792570510914065176166085881142608,3451292827882920550794293774977279880805595401434952518549221195816426,85080896283817784868445319669868371440,3496097430124663032834954894833,6277847114383620358743327955807371713856613958219077688819,20771713132869729046109493878726137,2436547711122496689609221283322,28272909954657347756900510285812278525261609235236956907482794831773605375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 35381264227798039613292777802010379516658393217188578468046183395536552219757571567387357043219615509828241253818923001448702729333784969192352819199227514232818112655459201496430859047255919562936261778541289856286245275328052051992486796884013123282636721808982058166751787473984738106325167634450108397149033774100273055544133033687344165883822747112022244420704097666842657850804706322284136049570992834854061344919583226905438861882116157844393967114013378214277605210061842944898726626070969126541062261715032332013180077633378052376496415332343757113060129529094262973860271028316848503780281299232674339963725348060914820641167202581022969514806900356512184919061841337855400647414549612120786998628124385162529150956665494758038740816925905318006635774723985279391095147514116048074092221708830870665058686686727286097716157875955118272214194753227465826506250940878216625113577831069215806475110694411438855435228013457091668976128272048553442315957296696335451007891739930032268057707179445059571871184882772301758978865890804604461722428509646360194409114269653909599335845036182357271277041745531716270846804878619354970503745128147510136294251051133948491133383516252104086289283206973846419373911924262250449299291287524012363711539979207797549427429279813904946282436107759506153080669080908885938227633861445150912689027051478182750764431272641042802123789367508561415600689101407145394319183444748313524929650437092346786403518158377020233430757738017134514910830185529542163612444300354009647052307604104755695532947285832514008920527417165194667857834486938762240048403835504272620224370603149558633711722950188511418067020024902064065585045542819221129563708619613643417706385432802003663634281376862811389104377997142101976522595413793406531515744990884847438291997816937696674008389151238326320675083635584751098377340785962220945150724729641521493856675235177136471746871425732209827965440885995587125458044679675215448676020093576708120849105579217323568928841673158917695100820413209542458171469062066003635232084580018396939624855930441136860660145358399713797298492024369634944958032604012226012044326063603315655627763146185220186467199732723572945593162714789855023336014081629054072915042311029996207841345640921019470873847206381467994311026374795153504468116619883177317952307971650417245774064948061641277304025180695374200061660827949064945484001895521209245076687638879458882574401221738796509953957437606599154841095696461269414685507115885532846033018833127247426208243234632547111178024287099428719313788595871821975916410426520456999779326494189353672149529548784612584993898155561215931984063616314969380865482731438832493910907324364607058952434301477086681826058287217614499209847496157009322672470465997635269825996969015754999792380563438792413444340757051480967302800835071953802188118051110266851590514520345189216225490032569098328048709813114706807099937732341313045438779319545414385740960453414776874865836188296057226595014608931219641359111142356491014931378234894281424426599689410186251863612650976899298697838251420988382714960309061631532587372087746763415464724411406438135159597985392342356363502885238591781694440436910874730662610195305953899845550226717340339784)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [421299992196014200822237846773982362055874701471366918432940269058,213351478877943934578174558548930469385,301050276284162521898819085,2416716485631804297076852039191,51428270716539039622907681914708064290290518206502921892175388,2525699947904541684425098731042,2832676409492867695369397935651,309521760077504764539870757,3763488853161210035821708484140,4169535603750789950874880581170,309522350535468915193945658,6277847119133500680068762439840598034338909767672823455350,2535602259293131190792571592325,51428123608934622565652950088411584367161529297072463052447367,51427927281874807461077718348908658959559446271794216281480867,421300393734365836338972958394636784611127157116927749376713858727,51428123599955156505891882558968144754952686424306413508402858,276871169560024183193870141,51428123576006990765796135311975311832208317881151635701276567,28558900518836120726630940724338585,10973219025011673613057445697631738572217098139,1393966072005812017716664023347488868933540,3451279661435736203589342094302539202423157086236233658373560255553445,461828554846766162560098215,494463352555136346871111595,253902021709162212166836140,299838398426794626219515822,275668145617477685215928239,36602664190497865637809,284129004662733820374687668,3723878398533872686337485447095,309522645737417289002295224,45749042318667342389178,34683914569881133916092,3783299521305122741461758975934,191031531319292801675960255,270822702007711306288635840,305892768649057673128714177,28272411100193290682011046315686091243049058595905249423390661326594514884,421299991975361793393162265622715811216469248471306620427115077573,51428172615864298474239602779080180642102193680803545576546248,2436495720228649482054496198601,1350402613011954167763103355039852359065549,78947109088739823743059812547433042832429499034127867947655118,81960117921725430509700991473899483591517026233839321554526159,79549710855336945096388048335387739687733721743165132301574096,80554047132998814018601774643100966314310098614279377823637457,78947109088739823743059812550759803711787895620496584988336082,78947109088739823743059812552301425316124633543516380147392467,28272087579186976798875470313366793064486661861377607360273495908824522708,3451182565818722753768978577460453225459191700742750777368854523715541,28272087579186976798875470313902076290113040608231238762205549392312868822,295009779797226828402892760,166171430985292026674336877205701435353,84415795379334564111387180996718665690,165508845783010271029999256279255359452,231604941448699713936387915671036605980073266332665884275794844779766941425630,56377825827973983313887,3451258259229324870489354229432777300749056138296038936754755918634976,295005647258153567938289633,3367337155829698736953710190563,227304768017763045266857956,308303093241988962637881322,169496854061085720575943409801896959979,308312980876996044913450988,28558900526089675608296524681813998,25962752096824622490822376517246960,5709682301696517112872505862614483629014392819,297423351251339651318587380,2416686261453242200233012404213,1257883702847407272653900193782,19960198792695831695346800077250551,2466271563903627561578576093176,31732093114755835895801,2416724952245188803124070227962,309522645683327902709424123,26043881727983313431868122499686399]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 588575083691610182249227456884837748953816404790678418210268212148175246386769174988511611192643913660239480163488678880929714972655718106620698348713303479108080403957323354931459151713767819567344034870215723206734861549019657097604080973711755394202172905973344580353304327979893419803383341024449675146748016662239413984895118323284470455194268308365954704875561129184136159732368875699485757839083541506343026219335983994676217756032057574719929543019173108748096499834317564443112833889910342186416362474188028057819149302718196177963153545883524269271020400153843677948021625182154445748593967580717990782867661567959688972556592536314310543729238091819798885692738434587926438351616456403432009180556632671394435355421397388179231594057791497358271160522619151415053861944810841047737092578025034346972592903920258491848790793818794501691158768416992611892361076237949053423754780416994833643732755331799618556131930554908686975324098220056863950610323591676297156658082205747208616229861092415633877771483214795379532501231896574317922581947120769219685980138885000337135348588774028099566621647010736552243287242287440269746675111373231309168574061203120738266010514456067201617691711100558256174653606046320080349093180006703136102768739227242869488731107511919344937545341897653699280461950985178622317856402055043245648306243255513122921752583373577511621022456053092161092872508656406770416569010593196519461305154943388788687289315609072579734959217848201915497687373281617807545266448760115630703377970897317739782793729703033556564801063003228501719643113414308385490411171523938534633372334449307938287693295880034112340828140617710168728974140714356795258180868923317484396823771074953040529743187356087807525759585458513655723718453087301692944090223690193484371110293766721485117922707043935043410619034578724883330040956464870231932357440218560778975516080271945644550451210185282328640484252143570156809781351699834520673705896130776459666078246587888042437634616815361509104983750934105149688048892171971779958961709605263698218803102995858235235981660433629868689318462317064372558434098909356086313497477307939323211087696954336270901668757417068543011516111882266754540648725683920960462800673826191845823474771310096373559688271342653886921771983052282726307724469395457409403792083687008491464550770022905681973551757356681314329558837554940262892502010857161479698620409337634331557233770432697576014242030382798236670742753120603141996481302980084929460716947967091831406316789381669695758931421844743894868729058228969416096348315797517328948045484064224689782573752556147199164240436672048681070936536880437327691303915093749147369670908196712726608509701553181766981779988732440887934512472007342744633584246192620622016800338449996411864286701035015466857633607662349295382995913387724324365497396939174188605467769433010279688670978741236395338249003162857776607787577448235649330523300136316300810805051785540725078302860366356009418327366388363665774847141358060967706337985240319799654974882493209596061082440172084398849882347695058212968941638587210933828925133442045173714289697131405074533464383397536736825958825232188156)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [309522645737393088470425604,51428270743479264590029120160993450423654465141848654908137489,6277664516926457060937396466675377359249925451028930404371,257528946742000473761554452,51427657673417325735387960094957400873954329967137432737325077,31436566948994058133536,696981374102545643634264981916586035650594,3179184781838457049551477841955,37635645818847963881509,3451261558474659117599637106170798491714972769835931512188583650697255,33059303885337755951146,3763492480381408787072150282283,11062411080211254139453978545289241812091936816,421295371660634732790788621137719777900908555964728351057844805681,43403303839772758020994036498304324652835452822560237275000441447300112438,304685907621590061551493181,421287336063086271658142061478679651122649599354294609255781539908,3451261559077628686128856055935317398095082178217496129703538974433354,36749301304219057397835,307103759260823717947416653,5709682307680071622097304717422663407875563609,28558900523671824005078462306885722,10304672454430092307594128318242907,301050276284162521898295388,31436548934595548848222,299844891680750355571581024,2456268906358843221427883909218,4107749086650343535,36306507388855989280884,252573441607734288093055238079165407357,15173064852528383440886769256276100,3451269787403884314288561968552211231018188393157925794494252135129221,252573928583635181723568270829062889606,28272802098412620572371114838776153475570076124941311919238675090579038346,696982703574217560394166525173456816283803,257528799204034895367741602,15542744517408752079395960882301130070539523986016091366843560723092009017954963497126,257528356446190115055902887,257528208872217734170648744,302259054529800367040471211,297423793973223808626892973,10304702164988673883398495185707183,297422760919513692418056369,696982703330828660862397584313145031958710,127326163086612497034411716487337930704212558798195702196537244571686962685527017844023479,1897307680347748056566889829744963805440255365006065134378521646334209959494852803,2525653999425228377071870550212,20446778552776890976761374972977350,37783526016212301488328,93547211594870013059671971689812988319987699458249,421298786796354517039134655632141926869946845343409530128481296586,2535609512109836822241314644173,20609027887392046307192482953076943,35126762546024131371217,31731696813386354172114,309522350517430324744298707,27747164064665387049172,33208012896797813874902,34831578539479455080663,309522645052762382226628824,309522350517419321306489049,259946060457416992473522395,295004613916182279050862812,285340291827831633759871197,1257880076069948437562737533150,1257898213499882300444222693599,421295773125339770974242575756612312794932728554828691320161083616,170161874024146974818928713785924264161,3451251682232801505876902550856585158503694133083462249447379390341346,10304672454427731124352693495111907,10304702158946406058651975116923108,10142413171556249846133802480869605,20203696703488673520364641367892198,20690246701019814116488561178747111,35049241881443711800614141754646761,85080896432375420562882314982115385578,51427534963016345793529978611258412105935402928016567066075371,680645826567266807663659115866879775744236,766338759660052605061112084373355148720193157012037869,51426627722661536243204603019339963541108310750836773159346415,51427535001927730939654125243724636629581061710686011110891761,3451287890364691555327164314686537706670489864181461010558648578777331,6277859094679567230079141956180044667640309814275527844085,421299188604440332062415794732406913107044923592713863210799636729,309522645665370678268043516,2268149173217337386396398952705,231610794143088348289548231391158425937579357727673494837776946202280012456195,229801432132036503306617717195569444336800544678097610990127759026671548539155,4468072241212072213,309522645611318701143826711,2476177510334555939558418129176,33060384707480843723033,308312391463996776758845722,309522645665335493895430427,37488252056408374026525,37488252021224001937696,19797979183146072394007623774642465,28272977346294484346103863779608953518712709622679262927529582251805155618,110348280337824833009084591246181799307020939501861,3179097725453571856390997418278,85080734004733911041550745019358290217,6277865077700244792871095597297654264732808738195366650154,309522350535431527503634731,309522350427358332196888877,276871759891869938404860206,305885979562621034836042031,51428221703615014748808330905027054673964019017653032043061552,696982702600533162113296851814684260573490,421300393709872851929349192456901494171223097788835075379816210739,28272950374823258246586931944155195991456078896597853361419856661342757172,17769500489930573759258854502375734,164844231250270890557362369942523748665,3723878398533872721526152503611,6277811192866340850439482355584962401975136887905939530044,276871759909884330202276157,2535573241235889101223127458112,295005647204103772118819139,295005056854223827994550597,252573441568004149662038090118461301065,276875449258699078823485770,259947093583189105867465035,251482546468226288100483405,299839283870510164278190417,276870726603950640061489491,222469359995307095705198934,309521760131525973862293848,30911660040108546434440618560201049,253228319048607898755269169909230117212,2069085621009077348776968584234575009325406,2416686261896018120989047169418,1742346751646820322385581551928058449928591,6277811181904320317894381442849116535058551352766329954733,3451274722511117636364333340611542950339511592352432685444343830323630,166172485660683059953377648982088294831,1897367389730012779019479920523619799829964102218069482009710488649367947792261554,151546921076557315087465407751392010675,122303661740750168514241605513676726708,307098446130153936842039733,252573928226992393530623672071119348151,127329563061018667372297250239951491753838694960056021937563536431999950323852899355894203,2525699947904505627032187019708,15416493386689754300513593473180095,275656339322847180016230848,299844891194440768168042945,165504139699423531142567377492159766978,37488107697127641096643,3451291179765593114195640985387998338481051091076964803340515851280876,3451269787402878916387963297700746932992888640992748396376413497631227,8475301421922512053858280725459447933429883391]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 443209469945627523269950657908875485088671980725731983688077388367038909680088823971807129861937482849904174970374028792249663574130780954059824592787425785286337937662613666125597861317699986341633042041392809466508815579964485100743626469961936466335122861966151357365197746255240794583653369841048248953542436202922756069969461104836951981711359008122994115052440993203762881402666881158703364690548776167435967720756400162907285444573043884528409693831407168500752549749488893238852381969724163907696989167659947929273003502873363573627790031403793244322718684403367390657822117581573822285248500293644239609037808644439960736797740548991570757467280593171587346553047340659877152855370654224172197828514296985320630041331873187601762703451219410763742232270077484952423308828717386875004507476821343755782892824862820986681898145981175380711034062779680320254765551213886990540465170195218908423253961758302813970661194671910082843122536781621688938617380803285809603035641796754097324751068569626847915365217858141780093189727506403066155630693303254907110244060596027952335864197426907122878524639223135353762184967051184610723065808685958361785360063851607879902038509217722697970463072976349193790786956514136242734561581416177207627283301546022139978081619355351355275586224975606916998303270774867659702344604045914279778424273930630033386653524775807180355181436884261755284983595297847576507670240527974360557362956396552330126823162280935206639919688902949615045234581538577747867825602201145199792565403787645530924698219488876849666731181119061858938154818767116057412449690060098418407961609311477802997229258894683960123698772360170119589607847421390594450132815274097500197466141590380225592404209244560077738845527881337141995890799922804759300415319430297006965763714316756744387844567074231798711545502569814704870711700705468192848493581718831299565710802134619426824773078502509857498208779086799709235449448752873869887509194708303276325301800541074664073944522009228032151993640934672779085818001137744070511216782715961268663516775576611591091730687553613899603437596417300931317665366382003826403071672869800316750658074880428380992481121251869913264577663802521806821389542032303152952692675741265200838370502851788207812812731705343937789482151396812651894678730688445640676300185276812966577587863605431322944416346990485715483638092871956695459049428678353105926525493300190318300503440579703610397861854025818388741928287811114164332195368817848945016145040142563453080193420180656126384142155769322827805597592995129024943514389370439802662398186223268443522037177658973524111649222203089838625341380634928383683135449955258192307354070344497026958240652827438078716115825733612879550661400716284857845094074937157802954466090514738489808217948906159327682208855333825385026861210809851906377514681318946755172025361705342091726007657463581781819184698624559803864682868056671284076200214163787917689112980145219578747209407128893218062513432676342281667633915502613421339038519377457726235682050755110434811325119938232847156826959671270762409520322398407314981980520261263965673094724496204736442556222267125661852838200241529292498568337386054364430300684583759427166611210195925039331995125560357374344523410538352510569075939592464809930780471980044735394520749704510193414415006099382933178090169458469071867305295518288494207241912974302405667916851933586594135493475532675407536052025787874632453008584408569035762808436835117038516472525027105522565170870729485275271269421019397738891783858247941020075866)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [273244834823031467629715987,299847252377682207286141461,1852179558909848570153367347758,28272802062203283821983662407355202309980854677430744567777532619634156080,1852180768130816098759598711347,13426431681889259134246946808126044473337717308,257528946796050267701944896,2525695110135119783458046681665,301050276302181319259103812,165507384894864844945265952432606913096,299849023751484439162298954,257528356446190116398080587,1897361963853401409743092369563669458154475290424459695249528594269962405977957028,231604941448699713936387852807100768784274734130714164808101145282585831809909,2416739461273719729719708132214,1897368297558592131812212512529443509383414948447490409618844226977018357071389568,295005647258153567938290561,20527660606810860853213215841330050,19797929612346304102956218670293893,5709682303027043301730011855023843929941484435,473909547334149812540023700,766316469351374152945161425588238231198189488966640550,309522350517465499452089255,328834907061401578908132265,304676020473101509591966635,51426627722661536243128371128031766917893598422796449945756588,37634672962157171811246,28272802019419964390813993089740980677588669117530753029378677740705588144,2387028896198043255503705383858,222469359995293901565764531,2069085620035521687802869211678606472684468,307093872112330767941444534,252573441607618231214372233678394139575,5709671416650001251754816520731342321277641656,421300393857013385806912017220588874979644768821713080106030638010,304670559425987830271615931,15542744517408752079400903623250387934819688380445632752252538274842199957600969073597,4314012766935669807490302760314867818091724106547303669174352252675007,309522350535479910310224832,309522350427382513131168705,290168910637725959495099331,305885979634685230510121924,20528175591076572076824785174668232,2387020428994507089476137133001,19797929608717460338546900405560269,307104349844871049873990607,252573928345834637301749856926650246096,299847254161309967449891794,304682957223349409549296596,14929646208587667054961133485564885,51428246232509615728022551516228963033480907275979100248777687,93547390000831601304657103975559169506879747302363,20528274684314352480884928457843677,301049243176385011509765087,167502525319324692124102191981284434914,1897367392379932891942865301193440313042328146488428345493008588023060780473557996,303467980349439185471185902,297423793973223811311674352,168167626293144642125350187736642233329,276877220794718876200477682,297423793991242609478181875,766340949548422716033374876374247998464508356188873717,1361292982525135343816984098966796717663223,23319422840687685444601,766340949548422715368598559760868929656424329531794426,51428270698572435244210425174276914207822507723220655214076923,51428270560875961420181981977605983678971894138478344314725375]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3506390325818380020314158708395858541214197073727003226309040178584881391122530966636153314890584669791312644658751312452628443386576633093269994360260239395489718959613922432636004237012778643455180617948584393648596467310945454483128707619062193784161666719155209563876969531192526041265399827687158418306019935428098921778390375457049185499687535821411920299976885699644840211479796302202779095919801327950665502340586062469863510877373697821398442916418756424338227152377541659578362972672852875610954722061759930812352584550793560015903515875923209408177986441348853754930605587057640420155702835042528700075854709192959653941959880022010647721633559028235256635485484568848302109806246202104883168477098076028765296296056817061224314897118685205423405526175822171431064451489341072827641766279517097511011893386425999895842302116567033154934336467207661462568333163578984026201673819280139721043627353533658742816380755145485809833468326081647712567873945169765705718000405993228814989945522035433988037236279801727345669543032973465478757585359538474505180828871451622461526741391588667773906876069754734455417182827294765982322820880454742069942618250357413823593915571933956186829196978093210945780739162825219823791195573522800642121609358718545483465566807692640019005230414010517515872008563844992402464367310943782153780136828344710839049377520309833078440648283515040572245061459467738015302631535112646999478227709716239198070361300939761539220577622009575270136007730505639061333418196365886752236838499215856042874481380721482733521745671864063175564145616433918110519512209794407757042182939578722458508790655205198898174251027237543924724950629247931367183392010045428239306891179889690486780590097299017575658892932535995528138192091840354226054104497058672844735431465801192116181988082652927637914942538711959144900025996058320870507151601700865987038488454011717619964807371311953010900461142413956952748303117697496894863575073108618466228431063064700309584823870375584195185334687060929878846272882202210480889580236151668732712307001133254256713344039190485854098943111189818041356355576159933313230195342427442887957357888219036851223375805466047531729063498950108543467269211213664485596763254474816488838403368671286919429905777185507305695330713929574005417493230835209088093505685749514475860123287029582892251632656676051528132032463511811059025656420475800482035639398859319606769040923866303368354178486660916306931271735872692644811524080277173202217276856509305308353851842328539054210950789479015836342706378592688822035553454498211812786561240974250807417085582792570368308501925583908630904072935263703310603841315084417887325828381506002145169980953468602544927070090487711921062826877844368216178159874646294986424714724926136113023283969537543217990758701721848510044516657445236827961507364419639332895460978965284788387840879000416296804394782783109135957422815428908677897187887057073949394999015551629402846561597838937469305499841146860622248121664418070329181065046286808422303569555475014939346793345274543431749488364379719910380857305164957125)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [186110094013833078342154258689424598025,276871612317917347922945035,421299790960959750699188251979567644036457693822809488632482538520,19797969280834093634738913020617754,148887166812645614831809204895482127528,766340949548422715368598559760855942914409257384191364,1350399957476322504020524118605972898751880,2357267558304716979222925649290,51427927428554767098790745975868780265198483853006128586597771,6277865078067448868757277327050885721954797889750018467305,256315592190391944733566445,231612340848789255019659083409420703264666849472275714039122550366453246109183]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 468983327121651219945299307858966649971398984447526946923154518261258593685109148511342620568573166715023959348526283490543042491679252119656625065715007569624096502865587305767874360656516230471639194543946770646719581388491886258845729132792147855076209352614302956740008211397195660949076177013777021915234539754018090184740726397234727531645917429557399527749481440855609655514838452531990222067952327924902670852591066610544925716886821444804262052980003414101018763397020716404739095290192434731560050470250185990801089472931175036750849308778053524376420915053610622428658781607333420872905465116084311141779982441131214064701772293062048150973157312838461899347680732363478261393224041518474421965283847348950938536519676343600799350285501834867043338034767222955575736511975720182492335436539263769453417015081400769347730616938415682370102447623766014845975148750730996310982486343453678615701251572707192310315161378068350402137564669921714788658662422967931516963675322233346424244173513971729356264470865241563953460137758581075414035542203042173602402214093229309964553470767138409412488107132258172019740242291849097324433869337342832508732468668236261606937039411335523579377338755029592666869690574481933817804493677127436658515979061664312707738185813364162780885766165432204700713942453446137183534193827703818910819629192130856676367578870755237288318468614380708393638515553622119521964257979052178271769457010284979716558933895541385602606909842732952496082063940983484253720930645281325202009428665403804819956781519140960781581951850655698310242232999126127317076251420245889885113149023891451519080311543136248482144139450738587960731883875329538180560881818437317181748918237574656620838549486848325568802917466089060661262878582173141703617568990133152239398803406095103302500193203524478314944466842242271190725609813247602603800193270432649650769125589655981001377939139353085110232809398144803522268118567445941227284693954530793235747524837825815091365162420789531559274747309961041341704445215487616754220242535645458152152094716960756329220444058816194762074084768798803475479869835672105130272629625443957736667376462044411604581326910536615557213563320068584077996531708280961199222490401983119037459514710435235653211993072114552432672127937477472751275248636223256569512193053239480019112131097048037249065075770254928845538484784441453554757861976043418657495655174814283372979715144537764998729867658548507213023316764366351225427457334847813002399333084486012181745713919639445457078501591801114320598669590277227646977191846202566742034272748291416375696162749134561699873409152271901654351871614950162357671951575067130093747151517819619726535656080692410139911935248615382195845019055011330868654894169916341355477283645309184087171462551554617071129874592329547419623001230773618884665932730681235030261985823634393753774947595999878)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20447125209835894902472200525096464,1361292981389320393919099802024787689317907,11151712103540825691087999020226725076443997719,31140950614475461436952,10973240797101630572086985925557503430237103665,766340951912530379486972329962265879119598274076386899,309522645521136743473456724,3179143669062061910571241383510,270825063190952745406735959,299846662568260596524951129,252571494337839955330280902384207963738,11151712103540825691087999020226740471217399391,3451182565818722753768979157279830381422054181433337668957796461094498,28272087579186976798875464466825014959762298310905715870271515184316163683,12489680591534613516787882594708682994537506410,2535592584787088871020418606702,279289906697023172663289456,2416686261453242204630790317681,3723878399419406447471489754738,1225128189454999478375732623963810470045301,1862087915222774184018051180154,301050276248127125394171515,37783526022810445784701,83086648750900355681845256570205644416,2505867516734332337680407635585,51428123614920933272160328441373877441967424545583162748479106,93547211583980312379665661105625224589244726421123,37783417923224175552133,10304662507381364878620179015968392,84415795537810231953065727845861959305,15542744517408752079395961485270743493799278676708556665094191728595087655962253928090,2387020430027794986775653557919,25962752096817538851017276697519776,257527913670269359289575073,10304702164988673973479284363142818,20527680415060857960770010820650659,20527660606810860853213220136298148,1355848463355920025909220346250006740280998,11151728410507038413374810112791394105372714663,16772011610451488073078474793501454906436495017,226096285172231957805475498,231604941448699713936461562264350980794331476270951859594957959668414374913717,421300394028643904358464484834628803119369273858820322112303965883,3451282953047378930078965777068258269695734187843566699695590809183933,28272990846016885814252682216904210208635993599570070628512935529239455424,20527660606810713243218637690775237,2525623776427347999349089085331,6277820161370380078961911697585097173932496014534106851245,2773064276442190584229998602160,20527660606810713243194413805709241,22717497199323296941325680724158398,85080895838114635156693484116245718978,6277664516926457060928756241214800780596782903193594210243,276871021986040802896422854,51428270560875961420181977982538377137164225307572184797128648,51428270560875961420181979319149189836940816411497004875884526,2248755372356078746049223127722726676211703,2693815560565733371444860266488,2693931617887372427395575556089,150911418452713448141907852184884556005095653189631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2716093258986946838189420306211276726870310204487595491569647619761549005985577585944512700462206212505497964804409514667007593113060453644023772374969649337352153969519859090082747728010798825716852468986616167618155589691754884678962988605714810524006215339330412939712618420174247300074147865620006398789118673523039380980684985852825582419049718954572319189730952233545445493966644285947911541233822749564886844059060666201518897533248126265866827608746491068133011772045874927861533992580543474663437601218474356577562826149869205993743969562229207208949130399726465420205691672091908108337827680726501092159520210851542872007759774588440663883372955840569075863204482352244139969113659075048269762703853960736797771210907921366899179142301613732460973261213327224246676411702137528745517628623733753943895995362435635263611688020801225369105296095827258951366292571659582604046621599071245329711579405726364046850566378446409108829878774494122808548950064003966980519135553809220050455411767245566325620516698528467777769487016628575429404062491370350477936208984679004437082214125842144613839393654107962514446729534595243414924067074276230039884683037594601289664222320380274149486299962692036845432821774570249330106525591597936657676789875416337453469024499435215171333980935445274458789107393826543126799511868122914739681531224339952532462364874409560510610198995636816612823175367814747292227042327336220250543583579755921748324390476835164211028405110630622954563925378188812379159858473626449152835656984106939972447655843297713332544759307639143422978268710385744975225337226623197252526202246597583132357796095753698063098602620437344448324511413652417517883557759376671142466028733016000385876371926411035120495387762138581597604718361964786242392124247005391947383855983202820642204792625561113738513699834304048545663021452608082229712356597044559677881308669088524762329518398229448343480138525382838477691300992387798244461926157550713587243643846926380778399998355278866858618104784437670921828899397584595696756765530449046676708040709366204698898847883339066209272762273859512107091616132953074827574156198153975434494998132769000532914862419247086975762677788784955514831086738758505428455291051062866924907922688997913406206154938486370161085316567586909828369629684198927694389506834366297720003476258564368828722171874383340468721423685582206211901177068387348857607611731255330035036475898430245949163419157517595188713260586582519362515409075326177979493827204473614895598670617333910720914076708461637222850108615056984073573267076206064370254759625150975743240337526645789315135594470388368308557806414359846234094316859321362119523824518552352813558541870006985910794243531385232724013029123001121432119643310372646051377197866653684939736227914583331294400090658054263179868028151596475969197218702898093117726565176094025284732397656614375605445939373812070164507751400996302081122764914335358544684995812628544009358522315476954913982083478779010075494085764189436531396157942920822307386620295988776664526302656852273606799955429820219600)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [37634745028553745442846,25962682755250377431154673724074046,231604941448699713936387918670039527025799435988066215167310037141081537030249,85080896155033330728815108903802218798,6277664516926457060924765716887831749561451303554917837243,257528208872237526721669573,51426627722661536243095684744972394508933944814233854375340525,51426627722661536243095688732656381863681563525655035216374268,169491742517519736497154972755809249791]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 322287060801242611466297290242760885736254012036348870759526414666632933375940603584591968272173931487607459010010630940112434967176150192077475550780212812827398232569899634100978583295495926078500183543574016822917457323866832415111692234638471761653435488865485700704859339141163185771351114736735989789920134541154064430400512995776719148079355266512522507191125182235049618364156990256794379006977288767417283872262281327439365662577166061775745959861001191380016601981884338637753064738849402515042375887540189379173452580258387520382350687725634032238769559499871078933774509596903699535333167204714408509094101471298341313232516648406761177192539165678192767896677060262250029512342179721743764887547628467837075072558433646449890198616844019532066645547141616129790171041779212791626542812997369965222170096439604136965399134859258992816885512892187979820130597827748069601284813048977748287437548437776508829817263988495674864664627360223274066591483462039275735431146769108543694954985293304598602028699531913727065081116333167786665426530340695468882826394355656714441426841507946609214766597253881524160531709577995653271312065957107104111610051480337775557016028376046162504095211845525602525886459701072141898208474308724126423660890318258179263748892084708715475447703526436459018243983236278340664641547797131324998612398583579662800215070439330492332271427672332778827484042730575652628246492873280326529592382454304068668738949063363618939374953297855627513955962760980630358141369249066104182575815137704147240652491020301706772839304744580169214037011633704515176747380975830943126887924451603314512741650862595284182680147249295568204099683865005085037845305850957870583915472046753999780530299349519165879660769656922242872670005180430513436422705302278044215751154354245631791838432138827721892538774027676900811892038517691549494343840830549342862475872538805235943074079587762317720412031340230119613493945792528770603324394813947871443681246201065293927350155016209319113828772344329875140057162936183601462559625843243541019833097611646275294256866555590934600623771642882077599804357126400300294216429935147871486499437944950897835077566455023761398477479602159078255381886155059508591160267379642798559292469224433470622183196747446874111506102530974708553222213706927219973935210359680759084452223587052588689384992924691849651042068387114778086375212758102706945602843945315449215066167290657972912144158880272083888326054705651519215406949877792213251378445092132113754240474140977869217442252222313776312639304898017363534247614421489116027275106703788524374015801290647521083769517682719831585476933021193657338156468012426731028276726142464782103093869312830320548880350574056191800225745953579001921950586752840281055119893029437890994105526401664679957802673679522203976725777627677070793154534)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [126291913823769722112944677404126489113,2080058390325826637983610346104371633105509,459410260233473144847772297,93544490887618915154408830009390625566117280852625,305894244748919932557601437,51428221679674157765740969290258986625693711225409456390974114,309522350517454505678580585,290177175950145438522714986,30107896884559181425515,37192960029470448069484,275659882268902548737272685,34535439787401395219310,19797890003100454867122787192318831,166172485690399667443894345171471870832,166172891338591740477356867312026037105,645089213097635430060991015230608180991855379181787700355390155634,666480772342811108609005614603853737556630945435024238578922072947,78947109088739823743059812547433112163117213647308131255069556,28272087579186976798875470313366793064486661930708295074886676172131937141,421299791304283645893952434887850008967365407001885041873264749430,28272087579186976798875470313902076290113040608231238762331661179949067127,35422018535405177449336,1361294976367178526699416910607175887793023,421299791304283637124897987632632698618911275792730585461752114048,151546921036939606610116493107076180865,34978161645170424458114,231604941448699713936387870773707020885699575101411015514631971607784167746435,165507384894864844945265943636241460100,10973240797101630572086985925539460442811181957,1355848463355920025909220346241205811981190,6277865080257872658200175704025260230405591430828586347400,766338391920557386288491515052425429930996628382985097,6277664516926457060924766041545038319165599521387702037466,6277862065545325630610381378188693539680469911812948536309,3451292827882920643582109725836198502593274873377238519472460898675711]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1876076370215078258390778195580436084397730773985291751741233324722955955916780406917871608830629832240019955811228354307320088391793181680980366746176748486934541650305537441041067370293970886235741984773766370158592413157276508728313663430094022914627896226161010378769333347242726332658819471300836446136569986662702007588942587935809738938065513430554304584765328774551142545982423097401530687436378627654965292689295658863840629871956086416511614637652563345389960302664029345298743016874529076964700733276810324484578980068256365415411378083012363362901428152034665928132082431907721657013874156962654236100454896050367774011417201762363546493103271349518718358280109596735464277996770973657101403372757579824963482376762211608950955869826187204755738977159278042966619073353332907489525662671737123356053599032713571840041223886008100387704922984170886625043887952317283603315221055125402544710640174688075593475292138362082483458699046049881851212567888535094341429012004291380969639383287158641044672015966767923902742249928970908638803350412250457842398765353598233337774460302336241162287085523319380131111343379642183182739386383714857382687995910727651292233737977910483604441798815152579593616990452437425555758705400916576173864138649124392173001750394199478070010306887547627946793833229226351115220930039179904002965281785291958466827317286171502936616299925898856481171938408681200152820928470520995825987115996761662503210097758863172676184745174812710861563155249905279825844928973547841309589970534179781945943814107776319631147122107720088858536554055759371270827840905440583930319490084553803959742893415965847795940684458030286115233066067902015317791203455735870698301203546695671812346483773165264496416636279992994381262016952127542633797996720341971039819579235577261340914700031507409801248123521369451119370740127802970379911971273995624118910592178809769365183029952107015055234737233168645653560455660613685192917488977738350098142208146902010837712453007751658188432937932262660984256165802801445003294686917169519540827128489405164599108061387510702971007226677982623614997133070078686242511708133258469496740509521508750367936810019285122227692215460388541608642162434352087180238905987775519989758454265895754169593760972119683132732814287986421560848403970851977125625254240690372420068521370994136145598618688129584091746221490504374189256393014519710968013207602923210034582476669755962472574361331385503260055351816694337362744366661040121339491742770192101213246230980410969315612339121144581657247822715168984240347302531862056044520336806148050297132180200725084588194711939507403461599369538193635865099126458645441247134268535903011060856440159802733847549150002990942430050164447032184376434761036403689621377234074830972314548156381173967899310552789014617451267115237849588483921151787061140609944910895489643492704644055007568379958840498734827280065299446164946940634459759634910186809274650308895111663345194797093329614401564904670296)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [51428221703615014748808330905027054673964019017653032043064411,249912064354854254770968840865172991068,355559865055418433707983146994109027556023377792563466420723860964463583603806,421295371366308777572864080915110492981404346827863436722049035380,1862087915222774148830722272412,6277862065545325630610381378921627789330999022385779092637,295009336624980509334482080,25962752094399687247816815367072929,3451182565818722753768978577427783459616491142672347341508783790533796,78746241833207449958617067288892600211477757921968340979330213,81960117921725430509700991473899483589097551046944396141309094,79549710855336945096388048335387739685314246556270206888357031,80554047132998814018601774643100966311890623427384452410420392,78947109088739823743059812550759803709368420433601659575119017,78947109088739823743059812552301425316122714847945533730761898,3451182565818722753768978309737156026384168912259564128961556885154987,3451182565818722753768978309802499547132919715494612291566321160596652,43403303839772758020994036498304324652835452822544520501331573131571014829,1897307680347748056566889756140274666813906736574229883367268230984169283631623343,28272087579186976798875472506556032822961373854316875569808445240056392880,1897307680347748056567493118072557120949668991752562564315332564114112214155046065,3451182565818722753768977596037079111405226533272467073898348126809267,1897307680347748056566889829744963805395348978284685880701576078207702124846820533,51428270743472322457251798372131923483857894817304941918334134,51428197001089999857516776786667742409125051517751102624672954,34535439787402737396923,127330048876489977780241419154327419896860326301739617540126081704971444002309752306445518,210377886208024209373015247,766340949548422715368598401304530914385734070296292633,28272802019419964390813993089741013346690384647552917188713408806574271820,231612009659332648724790691028753288357130526242057685815982996678611775171946,92816594896481717500214769836454189684361878482289,1897365583129023839563628619343168205658766499077275944952781955009769220537757076,126291913823769722112944664207570382230,127330048876501737914358505620067527552641473413657764403968797968157852852170821225852330,231612009659332648724300280482689237081501177801395185914224685780776621354469,1043088755042649042207541683670803721877948552049640376732039347745490303613267093090215046636,70000434408028857821324110653580960305404285224090399058957117854511982956825371483458332133451148799]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 27765290113533512220272920925718979184349934623091244205208559861478876840548179596288278009085492457481093239080139798689987249421959473380929391476982202472686242324169158958235857010627048832704492512575942293015147844710186270273089434960182547498499498734926514472954927047024437894891577966780063495100503056075510024228325318238750672190024288240224342013027745344611670879695418358165622571156107945824118981769088038688479852440034567460718380215328153659838428939827556489174330240735251091590459279879747851708533995953114562173387864694431797367380879155071723372339114121584494874979224496412848476121226297823963569151936098792395711514487117261024623805455081920992739072974213443475647639797728837156254433384855752655737417214843860148014006546043294105817096785356378900067439662305093854898471093472072974993703823602257543974466327661539632031533730545356642893615871191859047486402590751670028015674853936758590091782295941702158288133643737622306491160887654779908790038453872406602023241642459007869448246515319547575853024649164038732817344597131990315259121480002343349896077965432516360519908402555551238865224787273165447995886124483035411445757516246493005129538038761638434854303041650608143748852431281539309948387321407931492202739983987124820624758157491179865805052742863175353521798114196987396101410448288160714119456783761488739088802785851810850288689982472701102576512423536948550837581691386681465075257243436127799824015834227047949746595893127304322004024338378905632575181915946132071115091322656627889351901853241222370400082354602852447988192685378434943756721075803583440908614639328899853332752628366987093491011044130546789103834365919506454973396162287787580322175804629127100326224127833811055404646414599326443950063182851398894602308086441413675515858804528509741928261569959336414982562768271980006186249110620316327860130371473524141930048467120612738413080493647588285630832273215722163214752027663847132377481982952623006614603180549593213425658373577657834119285539208203353849465175628937867329075474655803601812044526066951812294683353937679877450309370568933474376566899663384283745462244995244784314645489433882539142811603129976455723696844117903403193310488732816147305423790112337734084808973126304701082673969178815539334509626432398202709010384106562020063635989646592438609509345181502813173245499389644938195032891012699487773059876809601622093193605417114512008643731567798494733237683980779251280531345102278590666556409975691978731115324336442013056170858676427869052454083448045131179839094332961389072264138013565276371240493645140582984034802083995619965260702704039020350789664285834297739692173643508330547031422215294397121760004079890900150934186934774324247959248828881856538694708589115165784408019337901744646362643839432872146365637248894470160314080450125547382390387861968064543122353387043482398712563158455429284426008027900295135920)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1897307680347748056567493118072557120949668991752562544498619938677286025156275943,51428099029130804257849452876160939779072403909889489485344490,30830530399284500837718460707811052,28272842526811076093974317226957653473271496082397021204300667050357862125,231610794695829790969536859927134585491354296381800304439041639238015027949294,252573928623278292400632431446867750651,421299791304139965667941810552162334484832183192019140218702442360,127330170293281263901734304789150197649020206561760917102516852859405755727447468320665496,15543233682001539052962564663193048621941239848572560944771615419248328210149964427165,421299791304139965667941810552161847677263329315228702416074354651,421299791304139965667941810552162577873747427012064227585717874686,11240887863073037592872764477720293733601554431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 27847950164137337276525808824768916136863866420429323049905921787773896250919527341332827888266366638876540373104168276592529191360043180944812633835306713161133801696262823484447192331348487288400676127872125828540299529550850548721104945520815852450608393425170815806807688858890909325815340196948799843495966550561020435122732215470950546669949207165137810458898227422154165452216475975659816738982855873514396110162005912214177733041504933577033198900258258565448036690224987185873621557656426002163740136157934284257030231273201347546809444411682984826190292959780732670848406845124063397694939651160096810970600818484198747664002714518175420886276122390281331541039942685339731513900562987377389628240900605327132731127041290192471707514149414823613118685871063990337243035805687211343971102116520496082414844801273511113245964130669375658392041369503154565244348252032605357750246934958147025964779128865622613997277342073557645175213077419678316007361919161810418701647057756447308013033052230617445449653901069704667114171288966445906978343299712724058178713570718534830324706278946194424227999983798012738676021674897900594929611938728789767017597772151240718255090960665364756119864216311143547240771341432716241233645508426832749312834285675147149517476510813144857830062364167771055646489326560332673765210064697252838511997875663504983570581545512393298680005042546694181386806927812195750572149703481390442319161731184331257991184834668549947268993326545335374500626283246654348356664383181985525093610224765998111184810158043634278358446413096443502863735339206951430381606146691842436291958064508249672505353333263295262212506097051249807705239947852809975764255964818357272813191874014811845371901719459606749406420865015924274729645456720058013225671588713624561226099957307834179070206003755660803002594126975213712140183504807098137905588833036742209784797426676937062784441948964761389109956326286219891205626550745228621327230566752359708350229680999394918428187580112855373485122957017902433010402234136870665914937372878039535334945723061628367514904663040726634057868458728260718724980586883315784432585657463607776179522406796767293266729197985850799864285817360120914674525090158794113198138196828713300281023907788229688807768742653403693022654464711778630116425936150354389751385508677901608607512104943362973207287196259726339363349236459453673876462304052117754301411030347673397588843270322518009763351787267874740970297721131111691903063774579835860255540359077100160691741475008290098164333792557300516653680800333193762554499889339162390736331941626689909946955375492371846612500037533552975328497962886630968687508296986759891507381499795979513983260053396105806360683533345717811880243156087607296277058304954338904287630814676064180303371296140106311366770035970997505223329954559941166027187388935569822208531250939091255144)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [287758586387105632583102602,766317930897634753647636693268415632928174489358741645,696982702843813119293798148591810379395214,1897361958000059913271509433114449678577622293697585575851985433261492713026400453,6277862065545325630610381378654158994451772895174482211014,3451287883132293399586323072104478446551685369079348346220550655226093,28272411106775509876637112921007731192202724455160373785642617449153999178,70510684356380124796464511565968700046126854716241997189787979,162184314865784846490311425783475122517,84415795537810231953065727845861863782,28272087579186976798875472506556032824955459375558777599171833986194256232,28272802019419964390813993089741013346689735521300619322696701780874408333,25962752060549764190501019967271336,20527680415060857960770015115620777,1257883702847407281449993220533,51427216215916832655488384118157638518987807871859846741406165,1257898209957242648199701639646,2816295215192978572415182743320978299314196078279043577009482972240883846220788200,3451282946618621435968196607196939414725333867662459704470235587195376,231611677890141743594679788375787215834103329871701470175328392213637488357877,1699093414302795230172423088620143064983371289057290939214196255064885580482567248902391509503]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 382135985744250973651619021108644325789901988823733092920068001095724642890193291996022398138863655309539292730466782123598305457782746205766316338101043824553143578814675430659476982695410860851574185244398229777168916639414735431619325943421656505223947559783601572276443060715524965701032769127873334000432632084033727139536273671026346461529949768201228177203655802032754616174527964696843515054680507827940873997320675612660803910205513567766008525040141541548334202433904164245032256985324280012454156289823254560614476408685863923092564442565558798705524611050127216272761341110600993494161819037429358520551018930144215354908758584500261562222967935047167684344594195687225666382319507654688762146515253538019341612660106904593890638944815064603109221555248971666231961491706005860684335590147062644854321483725311948860513401430485528145584022996203443828847695609544550970744088058557430456445375027856974098698856533120410282512037021543869957048661826563520172148801455189750464423391185219075463332154296494597591162884219157298287896885898416567645408229044666718988575161810066696571228399216800503434476089790214931270123112369516306773877916315081904440507042119114698439366748777829423025907938956075857016890816890179038998288745729268389434665458361814238032720812606942744662875792699724842608180241113991425698173577632673624032338761098651379125772591155568307275108746695437628736240284719029876526962673113175574349926911550255141000479620902700627524830659250358435394944916041879518655035205782592573109894599676165665988813977343819885066590870062673867997560369169180939271848928279619784933307284968085944755450506742133442690245654892845211843502687387102562700494734341449097141375371767935485418248231326557342752357018013513734188813585349859560008093912366067552315457579966541740512437248173254682816869450463422610074002787494405716606541465440033149720106842113447959301375025738510793645065050844922118465212531776553755434515279883338771571416924680306431017574162539410951784864175196919102739059339172886847311366051833233058976042188673045132036498223785472237814731056848705036174497883663650598505942597561250414075589213370106949870469145703298138153294002540234353410073113707266395041401306830625140262909015808925755762633813678682187120102674910128931013800141615650189596845336145524247293639665603543876972559276037326837815160784747962678542330177161300804088147971826080036803637599880282149619391797749932226828367582042160949114689663390162351766767844390849403265771666994788223602813350869708898006803488931358572888422345479644738255192121770932670691189202651567225224302558622482844506198783054588299150371703260935760368239755927798946780753064095201132561086178812138550936878642828334744262813351567515110599671919663080313333917634049857419273789351929956854955419819896494103076690836)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421291755240790693113760842697279198891762305963415858960281809543,2505880815361123995161929888395,168831915168293740355013379687035417230,20609434024821370652276727576015505,231612230582534975735565525008783039873156999761052159035504758578010533966561,309522350427393520863949538,20608790240389320507646643914683108,51428123552051151919064275083475834489185780397884926352863974,2535592586705766480248910164711,33059411797997385593585,6277847119133500680068762440028768549891651512548866306812,24339891873029890508270741239018238,19797889998264751588655474400473855,36749175161640532423425,2436561008569273250905637696259,309521760167592153471824645,6277790239317188031322755824370365327663843101164314735366,6277790239317188031322755824370365325597807764908844954375,6277790239317188031322755824370373791472745976875625394952,6277790239317188031322755824370365326188103575267550606089,6277790239317188031322755824370365327073547290805609083658,34683752310534458979085,34093528557769791255312,32322316867520503624465,36749301304219056386834,305885979634685230510650131,33797732176031713473300,31879811257309774590741,37783489987423336542998,31436548934596890374935,302267762221753456221336344,309522350283216747520439065,308303683645916501410689818,1257893372483076767402978751259,2337507670063300966395765469980,3486192698523052831414101717789,30831778362528642248748757804823326,20203538195173783657722684865164063,421299188604416373300654996637680278603615457258424508948153283360,85080896313541645765783302704748049185,165507384894864844945265943631678059298,10973240797101630611707111811769702385456689955,696982703006230871793214337769265763070756,421292961008282246395114599047378617449845685454504172240918983469,51427020044514614854873572201391709303190016652646028822885166,421299992196062091307889905800806060578754651424370940026484077365,30505942512520507894598563736073014,10304662521891426229021343541244729,421286934304043304904287468329751557441431935443173867829993583443,3451289524619407527435657177134374125205662292732191269625321776657313,231609027296023569905218648093657370770512478687373807882338792538925612053423,231611567623966457167757654249548810278331095607096164298845670820599424791498,51428270560875961464794374039859739802250007107169049025360848,51427927416576663716585839295674437082866141210545945907737553,4697622756786081747442772573609520334669974828031604735489243844655951785281945046146080573802226049688187884,573440552435697407834095131724653863228774056266900136388832942346401935242273041612031952157483855688694,4697624995437165171760260820629438916929988734110089035086800433727364422281101834664759456296746979035100159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 7196221150469335194511957903712779332896587296411213542746697389910940942423878082058176915673265042291396553008230764990104664214738345639017987762778216394836689549605678763449236829748709747766196020097930031826544533584045849387373678345279549967987712684604095950582367979126859830317597572883995060625257065697624509567980080009603190989928342003863337796961432572015517055325433823684262815658953389822480173134788538859325201707818054893279767186469606117875491549421846895752145619933776523938297733973731507758970684672931811917144853700751271458311322693022906450136762574609411882399300016084434600251388040249852933528615442996269504228008515318301495017739849815853069196733647154753088209501076120148568877591939430808667251022679621302457645944180733473022017125574896287793960062982997389370208141750726468321780985514354491995437181347564376803448625247626611814373792446671558213015249228609044700570179261951758735985501082402647804013357188617892348636212853328615335499747655410590956464690490147238960998272222535846800397022284294243950263582297988502759831782177906606110112979434796545060128328624638786318958863079759866672465228701674334920343745835934753223278457156282126358447378492183927513941515371785636444352670376621260567777575072475288626824385040987856996085479809602099810409663117098195610120556034358929191359350370775006517505940829376509661892429160886919185749120362771759473806785134299294418530300752030405682587787150010992336180508513950199621411908885084029994575044187068063214852349711361631407439943248174431658325395331596884698410346263182862811186374010275263138336231108957554582325081398199086578228617424722756711680063086980736355574051678431494451359843148640079981266553503588754614676478665144360748915107105532396366420374546528628968665001935022604529530643750354031022779183560138421160077913720027899126842930823017083839329704429364626633022354410004618798591017116015631986333563901731569555276420008307860866228593465705062680289964520160511421921512476148927051389715196960802215469619947267460787887323041474850085930967937365383782444798127747605212338137562847471597534226288602033812297452156257149699954418607242160733214175945697948759329130433899807928069690903799063359960016493098860527798838737486079378541761502994787211026889607366421467135890949196653896050297632807734329373311206445036617379589292736431282013370987933955898453203965642694031471824523308237352297041967317302911251561348689113425220767079297995529130479630655812759302697659011146748701798784332180006973507126144423704169337876432144474626643654730426907648228612397223091079510485217561850484403103980048201840656793886856119700623440552220928856377666809950212379551880127909963446454148250700452882393566752678141878059812791407149959427070558734532410267764227203419832445917526433413417318882654481742925148210209886087524533196975503915928656542966325505945214117283414751802595461274409559424004699006899465571156930779574172098616824324353257026640785433586194828990382040653785437713334477)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [93547211583980312379665680448438338423311521723508,213351479175094277214083173126054524024,421299187329245390943785224274614733374468061741698088309464413541,2535592586705640326683054880134,51426725805370768604212756763802616164887067121203235951392224,309522350427382513131173345,3783299521305122719464814523875,85080896194686101006411829217623586278,305895129976414305964144103,3644649027093734699704593593834,421287737797597336405710941526678464184009313598201297329881789931,51427240735845486509715563700837490430088001460758759642936815,252573928385564775880719306025218258416,18499657307960841639601579058705906,28272734687024809225911238991246183040091144963924080027150131829293364726,51427657640486404531007424477976251357472511609347995148924409,203120789515474282090870269,766340221563223166151149847400583739777819689233069567]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2819923942995373956893980100847610802237045023094920020677034388598614381093606853130359929642094485589166188013174551366795807643839223920998244503191899864424032108486759235050663643611103669518860508243595124986609844952821264116819222396953129073541835726797576998624350396371356333395512781109047667896914402348143749384809671716856407157626073068449846020422372011039794831082878042509269815126798706570532761599122211834280225377380933026749307278249691476523917581942222928074511663398960019632654987106803788124488067561605404586636788508298388533917609392294859935539088853603091490605018514640165667067964925176690030887140057774894020658466396356175243608936249932752704677204805882690606510244433981478134842972924197507082046548553109111214942998674223987979822893644632323757182765269321532734274304044570681071491893761348576797736901728996707900780147060318450674403891795743285535002444585160827051855796101282314426358615772905677768232462051828331718623587663387695418477026416996532165430864062434718005161738140175506659303394974240224446942947980724605547229748598381754094466413734926894960283245919698252995616926560150008012872278244520564987233854668238705084939317377342973388770710401515022187571454581946913730872476163911755814191187520230472209736753311621473334487514160040157731637667631783781798639741757020877197097353315495955962264820484744201316717958712430381162453977997120900226834979329420032221735475491812555021295299110705364791723998053573146772006181568200758117860788033775573199807456962162759437720616837025750440123912248065630529249612331304112209282533928444140630148413212580271338830782067521965739951887777282607420541188277975330866894695008294073456199666776444266354687762217388414408427613990294421652085001024153747651373893999087385008570009552927228501544128617210366036053395685137543544684209623955275946870411588515671838678617107608592271850983694933165379340797900082144979286179941563969595237027279927962066721147460677691639924901647762828001427680207303758900068324988445133746069595367952857684761075260535932942697268757461080959363350754155263644332642028749509411276389329438301832231448561484880730348746488817963110490715130269172939906513893839852351872119672920212273545045425101356932275879155470036771572930773776084610810172858256380052596424718495041515472892625482988350453132108699547825301409674120901077812000479144010834894407903039631338064155776026547092279086147351865751360670857024378774844654569177910805394680517641741359753898090828258939701097717679295101872329508438512568441110563444068055865847499047195728758984012724391413470521191484506495747919436322967205009265748903222224924510311467626499089912008034143337207735577739203704769384468729995924912056096084064378669980549587314428763835191110294644989125345625163041378990358835869684851454972066980715873)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51427633054703948177257857589279507136420670177620564735079941,305892030851352330064147974,51426725805370768604212761416830867209952186724816848354719242,6277841117842580801457419300178339679672804199997782275596,20609433975254674142164232753657357,6277739347637388489954848370698861708130271060901858555406,421299991999890700417128431834566352656358339623212671467594364435,23041778044314926414897535674627617,51427755732175102862546447021028778811704769988692870224066082,2416730997464690779610332050980,212686865177129276496447943445840836141,93547390327502673548767932423961468300124003939888,2080055731869835063316160683557780145878612,51428221640746694941972878249847668175158095158494832203052671,1222348912206619290098753128487817874645272115003922356876357614426585929897745235310946465418,20771713123198322489190257431295640,213351479175094277213506707967919961753,421299188530856596839076008765911339285222634014935739015852111515,5709682305021128614982271691762444252172269212,51428221706615114286644031027101342555106375182041733093832424,51428221532991640678579467193807726397409552529732168839870195,3451289533056690559076484785153741994926516221694047940551650315253494,159656301632058920883957097616614760415740225201315568776003016762364060705000669620123397,297428516934256602317960967,3451274724920887157667593220144367197255304064980357073052988496328457,272037975092747905303885581,3451292825471924943261853442009808583345839862634128498073195732973331,36749301304219056879380,3451282942601178242611488557273981437911339222406205627977415288338198,421299188261089483122590093939287779823317193842612149440081737495,231612120114239082563306502598174767777962861813685657669842824825057062074136,307104349664727064778848028,3451291179967539375303599243042875179995991866555319012462301996300065,304684727138066730312480547,231604941448699713936387852811486121200824191058477536417150323506423928895287,766340219823443776226037167714712165280803960239601472,51428000853633755990583863592890541772745646139095449043121989,421297581396596030627817456110866652653066694473583470939548333894,6277733361326681982576495408277008497152213406624936539979,297423793991242603572082509,421299188261113437499979768179607601987232618654255875454703417166,15416493386689754228425211498805074,2693845784153945568554172954452,2832481768008691151386056275798,3451258266662247107533546012550031054834805199772403862110645332653911,766335468917282724482655107722654549412240079283205977,93547479546817021283455641289513864391548128376666,3451223704437114679193970978454192757910700287894202441928965983483739,421295170670767576486946006940015478075747116771638635189486139240,85080896432356078487890469630212093801,20608790240389320507640051408320363,1897362867485152681635801096517532622204701645222613520506510249671660061559011186,19960040339997728289533482445879156,231611125993140993674645764574822504289193786772750860493255288627967671842678,28272869511444329268328866746499882879792944868677396662517501373444962167,51428172618852704036374947315118508294249876273819701732095868,421300192867110305426734776250076419000664769120245797000984835969,51428246232511077274283152218947619509207847350429542035404746,1350381342929577791822568420528339760887756,51427633054703948177263303437676312159848144719581561612056528,3451215476110834519132258512466249636889309183408837298357990776027092,473915451301185078440507349,28272087579186976798875472506332970917821586689468341632752392493220149206,2535592585820304750312342206423,84416120086082913803378940003683940313,28272802091830602171446791554722985209907876703360861275279696565768206298,37193104124863022020572,51428221679665387596278233549157361156837997080053286391691230,421299992073462457173227065128844286791116751332055396161883650018,51426725805370768604212752775793892298034158954394908709631971,35049261689694742664409618054461414,51427240735845486509710117852197167745652621194161806241609703,51426725805370768604212752775793307974618547492152866536962024,28272963881132700679879574548428523552388143776177591553795404525525186537,2387028893689268060276178302955,10385851615280202795499763614627821,3451251679621625266664910249469523034256227980167506580884514361227247,23319278725499609593840,92082364671494876976240320940938712678578795755507,93547211583980312379665673194883420735536473487352,162181069680248259861680213201934825466,3451261558474634561754580559165395342052642159711109448549621625174013,2079974652694362566906809013118954734827519]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 41101307144605576688511598130910063386881067398521280609254177133891496353588971504987448747652663379095918776876970135927944371335269184191347259759817308364578941608172106205090144219484067064126196824765331154575682711971983467335126428089474625725862543892448258547601744198126283317941845022070702614511092267531069207515406779608125784223335540994114390141331390319229151631169132626926437852951310664414632488872486488183294846202641630323847331354095547644596276403768249681521004019228877702084258291433699335104250090163877566840100315552489848950642165699957956437251220319073075323286011335766069320485450683556271456675284080270949498071891532435414730138737714989711566731742266454691607956663701358238417314176091321643220893067871481095109654058161283484313011940681356714360631419944784111554297994007045071596337137613720022890663206057794080207278959760035499953136453820881888461609693343677484517908171258288940360832186023286804710679835294539683538798386540706612680045263816324708919573724390418090791565761867830436263715801383108358949888574966617300465004779288231298340592371773194658290427125645626098123957040714413337403517541500861743309833226164126852054322782709156594803974090801886853769640390116157253854557713065360779448390676140329636753443223989846562887463964526282524416399252260787036416097733275149570612764408853058708140502220815894567873609781373859022633683700466408078048960578354508859379530982019616765389444012181464743212231075965232330345398607449640074240266358503445058068478128043562336023154733317305859432202307184361392588811467098690622714822946547730013404978479464854177379504846381995510512602220540951740535098647905189556129087267378917302100236093900790831614521220741178533902492073843239995217627203488568721310404192543088029657118509152925540406148492229277248180296895982761416183075693574009639265820296696059591487033345528830929266420098191235333149671111101690722096960267922981961843194208865236966831340388668465018916389501036814070139310189618768053277229890606703203697980079050136293465902223618466287225808795539311451906220248993809503467288910958872852394205280503570796821666541270496608224633744566593711299842377250300340089315067727251493585682277203180274079038838057712522334393432916124577391011756047504849126023488801884278742764230524478510688787009740930708197725130609488880365824894968337903484527254569849724246827136610781243939510726360615787816848895101339126793664681830863924705737499508201661353694605888043304355765050216052225459763602213468768276997340568999088932779048506492976735913223638623838158032709782644005676029955392574955970728332557111372249350242468358028496560167114943061331880246424486536471746845132231353583731703104200788463462430791878747324639702839418923381268401559834919885669514795478785496424132591438208306410644172108035192179296908436492344116799358630060633975718880687766377922783411431412442918873415806486870228842310842358928778630542662779639963693775382371477178791329107156874778164924005681074300922412337248330212176275917290143111179464466676526115228161676282949668529976663504183765586033280764715281330205799828617106272330476908212997623803769275478173689557433640829552)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421287737797597336405710903409071599698681526356456777239589992482,51426725805370768604212754105346416540128772868027324472146193,37192905966452840249618,51427878379718357367945384616723579067302041772240597871933715,51428270713527249989946325957067985266022182863157334081714453,51428270713544422678808233864615838522943204702792441777797398,51427731161356961773427995112144082105389899255108297198319896,51427535025872973765683638654518984926924633075034008291555610,421299791304199828775006884335691227179457884674144260665753123099,3451243449688308979634975146920571716402429364777463894790344536930588,37486108081297681332510,766340949548422716033374876351272062211869045783705887,299847253152285948957178144,3451261558474953356748233281776198527574006114164326669945663675873569,51428221706609631603699350984426276097232678345419896331876642,3451243456116404450640059851474117751100543215262366265860528756668707,6277865058700678884299559401560988705786950019515857942820,51428221688652891736633212279916702400064067024417281142602021,6277865058700678884299558833653519803540178148992821934374,421300192474692671376863596166812983290553939603532890595243505961,51428221595849364643167540602630470128620990630040134579304747,421299992073378641150273954435897759900088534325605383010071263532,28272680767131876659130740321825619133944888804425202381454639785122380078,3451292822257239685125308734767727147621693076212147535661887046727983,231609027646524269744482802965895660009242507919052105412876823998888214968624,28272141500726619175613107687050587108535894381870796785945487048455403825,421295974360472057022125027213840101624045427697247792053766502707,3451289536271081578061144625901435285079762099301467350620333000276281,231612120114222625308340608234492320568010043031179706887897070517550370961723,4278474325141597772667568863548,28272869511435891911770367954593711004467471910183280651000120275438057794,28272842538333223998177120037615259776436993814202175696691851728438344005,28272923434627668176342680800314667087782367495437386769624165576065595720,135287463047979375418343367454206148156985328834565668383934977523450283688957081230391627,26043812393671330495384355800758613,28272249347095908731841312039084104225167877037355114897840913093422397785,51427608534775294323036123854996589017481627382909192538864004,6277847113287672542153915501244444690044821583547056699793,499305107032317927720139157,231611347037743717843363470357116265705351017611898307241097602707034844608919,6277847101230105622765201691845352435990892278198819535274,51428197013062986824357733460417590883373085125466588953098667,6277847114749174179484818419448129522761104603202989242816,81853547903477443977509067310401100442682784659915,6277847101230105622765201691845409257423001661223191099865,6277847101230105622765201691845457614455786246390179346916,6277859094678095380896038935052703298133016722882044017145,1043088755285667973551355626042090980702902240420428281528074912757297573834679080532594047487]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 94073105758159031801353597387453042853762654835980462974856627224553922092560785775315496596896099771881607932249396826319389676524644646429516671667255610916196039646813512117502299690524702894053947319858994510094881401504967069162530027388922272738444436175286809900643760568121853970823914701522348248301239153968576442929111586253882235440142240115079269465559885112557597989610963237826950450901887465388001539098567388669141154947918721745892749714437353266949106206212300781956989738291493846259885059778947046248727257806358774000044076806334534405521282491781259715160530500936781589189292749539562549178604194505327852786366533240281134044698233053831446333473703811569968454737228903882568158349604632636625031262570802624245387971186013796636258248778422257180684072163806214437788938289412368526116629109680120277524680332990605251756597054818535525589389144248024348900426355986297333429277219257067452725935679218704807069313635710407073290168375638783199848547821993509758872200528249225750124371264337707861473395069990420754815500986676433629111905274857742786210562893807019780415547718402389739600985081444024710950285298636841250683446655516770895483670900404116037277017036707202838225336372419177455019772263796963938376574533459077284873358580679134653849028483881299468136771776284995600326133714295830778920586306365778930747487996461513979399092447680626017678781298903501950272397845660038380127160930805972220623940925957817310427096707889172038684843198849468670040646234456698497443394880841839443378926761901487544119673448218253422196128061410446826786926738475002722102449268342698459924006297802583830552597403857566596533435544442126967505397701228371432844638418775384588720423897815900478841886887850920676953354109833670422453383363030231047602518620761368171994153385202861550728101427551369891201709007835751575374034855619744684113613866115442586342152128527647701399637069963451887746973456859710950470953326671143813846618084957597612954313478466350228226761945743326738546774231576278419753757673632438448899065336081951274529100111766684536038236762470105978536050294229424540685127608066032354008276399288998883374162885001338534953911491991344987734894107845298912994719977646194617835113306956549312071307935270342932435538569045954133808479395907561499776376908553350269177114606583635906976001511398017045180705990674136877382298966401671646430437482170654202499763769221523483996416082016710791912216267461074743604640621795317034416963131964614064430165460584486075034836119465187959276803376329848064447872437293224281442705231062786179468162432841419342899175037413333902795662853501776039741982552282392081502945994076546859495509852837924664085382577606036058853394195990258425259999966664713016350652974989310557887544100795483790688538013213123660005416618239275666883387285888200296744941148373990917668843524587854202684739326431732175562741815149878074326843138011074258240566130459615203902530820014279699630714701512458460371439315059517)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [766338757474378127778955284649090873534044467553548833,51426725805370768604212756763802685510081006035947326272354850,51428221595849364643167540602630470128620990630040134579305020,28272653807186615750982030572245771540688054392389128558711816792382028480,766317930897634753647636663521586915490609016538577601,23041728536384761556603573106817732,6277676489913423901881439547549032971070575047677626465057,28272640309110522333615652362460556615321852212597212947129648236454656803,3451279660431228238523986661517630158319423125432978321567743206144807,51428197013062986824357733460255014760386653371024694536223528,6277676489913423901881441008199531382180348290190843755318,51427436895274717343483987720129855251220170019552512518830904,6277676489913423901881439547826331539870428160663997037369,6277772272346274280535789663181917362300285894453424470843,51427216215916832655488384118157242355204317811920617614523197,1897363773656841084157743060052595385215593114910527755643419605057572297910434629,766317930897634753647636663447840521906621183721126773,421299789931011988065138552506411352586577155397649823265553562487,766317930897634753647636663447840521906621184526433144,421298986952400404634052057156707546028795416006999703648553843577,33797822252425529310074,31436639010990706178939,287751944694438015379028860,3451261559077628683128027819085640981293287058807610181039129417923453,421287737797597336771175619181059959810965000528891067723278105470,1257898210547538438770956188543,10304583307029899939650846805998465,6277859095045344183509156662187628694610377765760619953026,51426725814350600217800020272169583975948570684470188751895427,6277676489913423901881439547578743533636791695957174434693,51426725805370768604212752773765383978890199445795134040357766,766317930897634753647636663447840521906621184526433159,51426725805370768604212752768734900680739051406995285462203272,6277676489913423901881439546964709555459040743640416435081,6277676489913423901881439546964709555459040734843786345354,5149771101163569798117805592491472146718748159516028169274518481582987,28272141500726619175613099646650470667458558210140874583552925982417402764,35340392484715724509045785598311335983718570494035316944755718215594457997,3451189148037917379835583452960259871271774310057588715583301258886030,51428197013062986824357733460255014693895438144314910574558095,421287737797597336405710870722688297204751164066029226695358069648,28272141500726619175613099646650448873435365764999245991834283652778965905,4314012754481899964483128124793864260855088099690434011425323459984274,290413120931957747954849723941746838996328183236219751613796115669487218244499,23193396553385430734980213611511518319584433050229938218994083252374188863995379497876,231605383173952464286622512305726120211243672917439704902165978889793450064789,31585842472061657808681278409232291130964657508188702772549991998698240919,231611567623966457167757654249548542511480413239505767376936253342978375859096,4314012754481899964483128124793864255825020817095873803941392457579417,766317930897634753647636663447842145346211457528675226,679644808899463466178606485148959523882415591562219879210110860187,35340392484715724509045785598311336015620285841219335597043155616599423900,766317930897634753647636663447842145346211457528675229,3828733714473188448179121853227469032611937747228312266492319457917854,15542774161088664268275807197663300631274083323433873873537150372164091070237528472482,51426725805370768604212765404839373125611787080708960264567715,51428221631767228882211810720404228577456362121104332755483557,51426725805370768604212765404839373077254754296123793276320678,7927256305815276194811580948907396155698447345076869342007248632691591468683368307599135697114324259478354863,1222356873264213952624649333262155977050172954092959626320962756087419166187881421836456115131,28272586346428846355795778257185784996288298859833392662459697758064262130,41966068977634665744983151226097280457952856496339527135024253286189284339,103903488415171552728306776432480650830492395149712932477959578738027002840601059412538687629801995263]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 2704740478706116056613069918710987083783708189894293494935452755991698796483773777700133308118290422663039053806962870327254112014815118549452378189970110566208069716512258339678642250253919585322259240857189201544974831733642340982368815654181948384186382840048929889760697884217177781041944517486271242771055046420843315813265394776073758453383682353170054272756726758058513615442470378803877187556697173730188010059631421653082653624368975693795044660284744204643745603197584865035670176817344377318468118322339364863547250105004917071268700694749181697938786196069224098848830592898477433635558188899544265965004915812389617527495747949544750685586834123950387704524357327849117967595726077942398284731768184448474494365642720721235574936951024741922566182177113856546936061965440198313013904264850374789800399977227005027775088289157315042540391053729546645604759264919000185850734685474551309553618122936033768646050520476106427341357309856472120633242870155913354922844245851257415972342870585748391209320451161374969219393393890546278254011774024774865899004888920303323647412024186733978827904459376233362815472235972411261751683345374965864973846765602587484519147541274194609146007464887677871286600575016646477901736992669542700161917764871730695400728681417524284221884435753678171702516516152180302328175287845625248220764998549908087609414000809076672947485654736781325116423071971548644869812200564423590599723364799673808598382230731105840799690831664823307134047445808561198696785241182523218380816689149811432259992198134718828462171311171826270943563454424519695959314254205711617143285669465166257228600654347724410298565185242373980964820051035740519575380527368738987913842367016541540654248210997619279974472956150358239950574099554654165628726486716700694314937558054352226952515635687785719019960587321442093409794629437496637448523567317828435274214943264188840671504718119300633012282918239963840142761097874525691557305298866242749364167476012650531813836520379357771685417124771415346535764415979431089492477378208612795517832364276783627255339727167608674554585568924690392454541208916993230274795546229043722753482075532856561700614948037493334507932573120499788716185962269245741446232707742381316280889498818287851680421142774595076259782647518834543731108979353173275434799353612153714261583818786552640342350343659304777364052592798087732044859223838020129983007992981048282178743468674292432456953849600292837676322660247832188583795540948071574549576687742935272771540432036946573122268554414274461524257329335004078459519168504711362998739328979913507830641776806013274897492480738558934689363738494230177345642882957310595721200597879298364846425858156170905322161433705781116760104959514310891990956983427621027552459655984262702092690337026863618894320945208138103686247743212144946430685582024051235516437923492877615158355010783381181841494855855125224002377737349675508136975803535222950870920389822794864708070684413120054972735735545115317401490961435366405704771605783658714123114166835296239328495953505876055682956481571584583038433469412489002834232908953929464615573047427982223017)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [51428221532991640678579467194862451417268087237529043481836630,6277676489913423901881440602551301832446531757741402143894,6277787238123040548981672068914710764429120754022393756900,766317930897634753647636663515542286392535870665047408,421287737797597336405710870721355823706506132946001783891782581619,6277676489913423901881439547826408913041470992383533301110,6277676489913423901881439547826402868412372919237659770304,6277811183365866578495083918087008779084295182192003169750,28272869498279288154668601397644882747137377791461820200578656187590819295,28272869486759952784398029607422327488189753665377887725363663548539911656,4697640686774031659448331596454878351255412341971638358592211811051008867966703292951399630428313734236388863]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1251101854115019495929959183811602669560241673349689881169026888938968964002099771876657725935774787343327632567368421111549884259944847490049194705474429572025268644609372905993322406558431126999287724904333121944330046008960782957800815669692034387642133921805322721562065622362724895758024415677022470802292213302489042552513025470042184274998241836196668649580378694235376075238573902239125341386173877195327902938065386222627982244876719983571382870231126305798693522539956484651772817608437226350245184543670774188243640230981085830125869496298958917694212078537215669073671475175686510701858319910520633561253133478516765238924729832334518527796624150815265928578378470277389594009459697682667376750864775562422183925178314220949865837651048494208174983889226709029618756514128621753112310615759513267260864816226634844081222682998090546393938904765030323944420309890908269609495509592330250646183653173982854881873016875836173339782771522648008010195506801325531870370751007887696844213701867265106539944034119970986810398236471857400683188860103793270803322788085715435626544322860990399616474618153343840504239622062789990819223983043794216429960567920074150005243027600731167576277150213260408591340991711009783678296500454558134561237367144711134972632379992503244778465106978643857590815843432860882770846933981276666319650996788035499957590575682326534212803584631864623647194459043249489593017239215339107085415268295950360738185941427275007590644964244753324270884830783893808061263951338073406725107936669644990168258790171099201667289937383262366604846169871106822072679760909076041141199438751694602513521151845528155351508679956779719156119016457558224096027853822259635422922829517349349484959791527984723411343676375482699436517957405232924200968480798463001364708657292785594331508320206736034286419081851549791322790025139671956836878539167089398350381936178648476150278365636548745209092834535760213883508415516479537782244868376475059633540854385042459976036839867987344425017775168957965625317263946722782077482883256562018414079608741062826310512381368087803526370130585784676839545237126332527254965076290415754303189504758606850500434366324517196259983878947466833042436746619089029144315659386057762472284848751539450673625816558567156849077742428059722379547217109138639372706810797783542606984134045300618680736951250540481079389878112780014733851375478582366024473325550558528862589099208631424193474905910166481091738323645581227868411673516329781286887546685561136222186923031571581915800064735559499342982060530111976270513309228174186295268592929661458191990645883107195987772152274661883004542921634792702291603654959663472159978827662842508147834522418255548107207710078483438649299298622464975967770395919404218355823783172895881162682282824572384946598807625581262568925398579667580417932007821078477)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [93544669299027679888627522393535219959304343699115]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 172 s23 15872 (Replay.Compact.unpack 172 15872 345813775787355875272575075450934393796731643879503084075098515561858640365437054081678958513002004498416596546865206047749925458366172288061116600718748014410212909948747180905908119282897545707115309336416594765230987126674692769210788097786278378940280408289993874193056080351727771094652727944675139101922173801762936782312720463591985733664992621762665134955324824248922965022205087948520050728517495946352389788480734858912501613504898059320905091070500644295864039934952053835329056632582380453433414972285882566108997290880627355990141495160123288919527402309667769581150517224047642367878822644984900666073745274017454383201396970491068653900266779935992771393327787168062610961407343049201450854881540044381949638098634183285927570224759685709450875706396624744979259865531486492155867360341944633074142724507071981769051993997819607793176745731077985844509739260365089868694523277875326463026255024712580754263721902782)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430451889987267092679632144249933182575987388383277466255360 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16043
  rw [show get s24 16043 = 115792089237316195430451889987267092679632144249933182575987388383277466255360 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have bit11 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430451889987267092679632144249933182575987388383277466255360 : Nat).testBit i → i=29 ∨ i=40 ∨ i=45 ∨ i=52 ∨ i=65 ∨ i=156 ∨ i=181 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430451889987267092679632144249933182575987388383277466255360 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430451889987267092679632144249933182575987388383277466255360 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430451889987267092679632144249933182575987388383277466255360 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=45 ∨ i.val=52 ∨ i.val=65 ∨ i.val=156 ∨ i.val=181 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
