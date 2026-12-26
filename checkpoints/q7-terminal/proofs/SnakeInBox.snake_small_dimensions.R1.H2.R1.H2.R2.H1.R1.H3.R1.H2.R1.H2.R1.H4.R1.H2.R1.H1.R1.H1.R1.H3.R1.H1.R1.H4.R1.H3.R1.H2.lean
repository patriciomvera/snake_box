import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 1275125763))) (.fork (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 11545476112387)))))) (.fork (.fork (.fork (.fork (leaf 37934023614467) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))) (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))) (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 109410601984131) (leaf 109411004637315)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 79791760605869319544422404))) (.fork (.fork (leaf 84122371432581) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 110512261243017) (leaf 1138699)) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))))) (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 6346382602072256233604)) (.fork (leaf 7526974222789667537028) (.fork (leaf 7527046286980976582794) (leaf 7527046286980775231620)))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600770206283894702214)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582)) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 114910844559497) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 1204243) (leaf 12645793161219)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 82814444134824463330082835)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 85222151577731)) (.fork (leaf 98416291111043) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (leaf 46731190509587)) (.fork (leaf 46731190542357) (.fork (leaf 46731190509573) (leaf 99516071190675)))) (.fork (.fork (leaf 117108257235091) (leaf 117110136283283)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136283269) (leaf 1237015)) (.fork (leaf 30238650343447) (leaf 47832447000599))) (.fork (.fork (leaf 30238650327059) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301523) (leaf 118207768879251))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118208171532435)) (.fork (leaf 7896026205551422750854) (.fork (leaf 1253401) (leaf 84122774184073)))) (.fork (.fork (leaf 101715094462613) (leaf 101715631349911)) (.fork (leaf 119307817394327) (.fork (leaf 101715094462601) (leaf 119307280507017)))))) (.fork (.fork (.fork (.fork (leaf 88520954912905) (leaf 101715631349909)) (.fork (leaf 119307817394325) (leaf 101715094446217))) (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119309428072601) (.fork (leaf 119309428007049) (leaf 6789122479188201341064))))) (.fork (.fork (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)) (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)))) (.fork (.fork (leaf 1269787) (leaf 17044376608787)) (.fork (leaf 50029859676187) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 120409073868947) (leaf 6862900449933387776138))) (.fork (.fork (leaf 8043492070650799079562) (leaf 8043618172539944263818)) (.fork (leaf 8043618171440365453450) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))))) (.fork (.fork (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)) (.fork (leaf 85837127663781805736230924) (leaf 1302559))) (.fork (.fork (leaf 52228882915351) (leaf 86440483642843358226989070)) (.fork (leaf 86441664369572614550798358) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014166282391)) (.fork (leaf 122606218076311) (leaf 122606218076303))) (.fork (.fork (leaf 122608365592727) (leaf 7010483411371519295630)) (.fork (leaf 8191075032088930599054) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)) (.fork (leaf 1318945) (.fork (leaf 18144022470673) (leaf 35736342749213)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 53328528793617) (.fork (leaf 53330676293663) (leaf 35736342732825)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 53328528777233)) (.fork (leaf 53330676293661) (leaf 53330676293649))) (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (.fork (leaf 123705863905425) (leaf 8265006124671624773776))))) (.fork (.fork (.fork (leaf 1335331) (leaf 21442960056323)) (.fork (leaf 23641983311875) (leaf 23642117529603))) (.fork (.fork (leaf 87650737709102135901454371) (leaf 91820295217283)) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 98417499201667)))))) (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 55528357404707))) (.fork (.fork (leaf 55528357404677) (leaf 88253503491431971867082756)) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125906229436579)) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125906229436549)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 30239724199971) (leaf 56628540203047))) (.fork (.fork (leaf 88859811084653856798556166) (leaf 96218610196643)) (.fork (leaf 127004935774371) (.fork (leaf 127005338443943) (leaf 127005338427555))))) (.fork (.fork (.fork (leaf 6715398561535624495238) (leaf 8486322021408760414342)) (.fork (leaf 8486322024707362447494) (leaf 8486322024707295297670))) (.fork (.fork (leaf 92919941079177) (leaf 97318121808009)) (.fork (leaf 128105521160357) (.fork (leaf 128104447385737) (leaf 128105521225897)))))) (.fork (.fork (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 58827026571307))))) (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 96218878664867)) (.fork (leaf 102816082665643) (.fork (leaf 129204361732267) (leaf 102815948431523)))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129204361715875) (.fork (leaf 129205167055019) (leaf 129205167022243)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (leaf 1417261))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 97318390292645) (leaf 130304007577771)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (leaf 130303739125901) (leaf 103915728511141)) (.fork (leaf 97318390243469) (.fork (leaf 130304812916909) (leaf 130304007577741)))))) (.fork (.fork (.fork (.fork (leaf 130303739076749) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510375) (.fork (leaf 105015240155307) (leaf 105015240155303)))) (.fork (.fork (leaf 131403519221927) (leaf 105015105904807)) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131404458746023) (leaf 131403384938639)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750))) (.fork (.fork (leaf 8781442908838841073806) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 8781505959233624260750) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622125) (leaf 26941189365777)) (.fork (leaf 62125695688749) (leaf 35737416622097))) (.fork (.fork (leaf 62126769446959) (leaf 35737416605713)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446929) (leaf 97318524526761)))))) (.fork (.fork (.fork (.fork (leaf 97318524526737) (leaf 132503030849709)) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (.fork (leaf 132503030833297) (leaf 132503030800529))))) (.fork (.fork (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497320592) (.fork (leaf 8855301943827497287824) (leaf 1466419)))) (.fork (.fork (leaf 63225610018867) (leaf 63225610002467)) (.fork (leaf 63225610002451) (.fork (leaf 133603213615283) (leaf 133602810945699)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))))) (.fork (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 101716973658265) (leaf 136901614280873)) (.fork (leaf 136901614280857) (leaf 105016045559979))) (.fork (.fork (leaf 105016045559963) (leaf 138001528627387)) (.fork (leaf 103916399583387) (.fork (leaf 138001394393259) (leaf 105015911211163))))) (.fork (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 35738221912093)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 68723570745373) (leaf 103916399665325))) (.fork (.fork (leaf 139100906021045) (leaf 139100906021037)) (.fork (leaf 139100905971885) (.fork (leaf 9298023808194401632412) (leaf 1564735))))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 34638307647519) (.fork (leaf 69823216672815) (leaf 69823216672799)))))) (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 140200551768223))) (.fork (.fork (leaf 7084410014100092207262) (leaf 9371810785588751548590)) (.fork (leaf 9371810785588483047582) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 125907840311429)) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (leaf 13893181639)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))) (.fork (.fork (.fork (.fork (leaf 14430101703) (leaf 15503843527)) (.fork (leaf 15503909063) (leaf 14430036103))) (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 48933166964805))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 57729796874311)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107668906183)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 7181393995))) (.fork (.fork (leaf 7181262859) (leaf 817072465783336024931681452042)) (.fork (leaf 13893214411) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 14698537163)) (.fork (leaf 15772278987) (leaf 15772377291))) (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925)))))) (.fork (.fork (.fork (.fork (leaf 51132727140427) (leaf 59928820162635)) (.fork (leaf 59929625469003) (leaf 51132458688525))) (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130306155323595) (.fork (leaf 114912724082829) (leaf 121509793849541))))) (.fork (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 121509793849485) (leaf 130305886871693)))) (.fork (.fork (leaf 8707854109071898083468) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 53331750363153) (leaf 101553901350691461298487368))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556937) (.fork (leaf 132505178579145) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132505178579089)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321)))))) (.fork (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072))) (.fork (.fork (leaf 1728595) (leaf 63227757764691)) (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651))))) (.fork (.fork (.fork (leaf 133605361361107) (leaf 133604958691475)) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 51133264076869) (.fork (leaf 51133264076821) (leaf 102762974726248130400632900)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 121510330671253) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 48934106488855) (.fork (leaf 52232641372183) (leaf 135804250415303)))))) (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 135804653068487) (leaf 135804116066455))) (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073))))) (.fork (.fork (.fork (leaf 66526963769429) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526963769417) (leaf 66526963769369)))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709622493337) (leaf 119311307448473)) (.fork (leaf 123709622395033) (leaf 9150593986187843240136))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (.fork (leaf 52232909840411) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (.fork (leaf 122610245001371) (leaf 138003407790235)))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725987057755) (.fork (leaf 53332555816989) (leaf 68725718605909)))))) (.fork (.fork (.fork (.fork (leaf 51133398294557) (leaf 68725718605853)) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 139103053766869)))) (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 8265136760400524181660)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811344028) (leaf 9298167940976811278492)) (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308))) (.fork (.fork (leaf 1826911) (leaf 69825498701915)) (.fork (leaf 53332690034719) (.fork (leaf 69825498701911) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 140202699612375) (leaf 140202699612319)) (.fork (leaf 140202699579551) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690018337) (leaf 106390194929471084095537184))))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 123710025212113) (leaf 123710025179345)))) (.fork (.fork (leaf 123709890961617) (leaf 123709890896033)) (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 133606435250403))))) (.fork (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 59930430972003) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596)) (.fork (leaf 130307497681061) (.fork (leaf 125909316706469) (leaf 134706081079461)))))) (.fork (.fork (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135))))) (.fork (.fork (.fork (leaf 65427989127239) (leaf 57731273252903)) (.fork (leaf 61029808136231) (.fork (leaf 128108608643271) (leaf 131407277777095)))) (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (.fork (leaf 127008828350631) (leaf 135805726941383)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407143297191) (leaf 135805189808295)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 66528037642341) (.fork (leaf 66527500738633) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 132506789404901)) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (.fork (leaf 136905372803241) (leaf 132506789159081)))))) (.fork (.fork (.fork (.fork (leaf 9150666052579048063176) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (leaf 61030211084363))) (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (.fork (leaf 131407546245323) (leaf 130307900334283))))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 68727060930667) (.fork (leaf 62129722712109) (leaf 68726792478821)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 59930565189677) (leaf 68726792478765)) (.fork (leaf 68727060930661) (leaf 62129722662957))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 132507057873125) (.fork (leaf 139104396091627) (leaf 132507057873069)))) (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 139104396091621) (leaf 132507057823949)))))) (.fork (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 9298240007368016167116))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356)) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298226494919463764140) (leaf 9298240007367613317292)))) (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 69826438324271)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)) (.fork (leaf 132507192090855) (leaf 140203907735787))) (.fork (.fork (leaf 132507192090799) (leaf 140203907735783)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))))) (.fork (.fork (.fork (leaf 131407411994799) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946225)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695729)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 132507192107241) (leaf 132507192107217))))) (.fork (.fork (.fork (leaf 132507192107185) (leaf 132507192074449)) (.fork (leaf 132507191877809) (.fork (leaf 132507057660081) (leaf 9445818464107210014928)))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332435) (leaf 8255332403))) (.fork (.fork (leaf 7718330419) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547)))))) (.fork (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747))))) (.fork (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 64329148571733)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))))) (.fork (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 65428660215863) (.fork (leaf 65428660084791) (leaf 140204444672243)))))) (.fork (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 9372063017957162926262) (leaf 2039929))) (.fork (.fork (leaf 66528440295513) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 9445854497302812360888) (.fork (leaf 2056315) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 69827243696235) (.fork (leaf 69827243696219) (leaf 140204713140467)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))))) (.fork (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139104127525053) (leaf 9445872513900345131228)) (.fork (leaf 9445872513900345131196) (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)))))) (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204310257855) (leaf 9445881521099734106334)) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)))) (.fork (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054)) (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808609) (leaf 70927023808577))) (.fork (.fork (leaf 70927023743073) (leaf 70927023743041)) (.fork (leaf 70927023611969) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 70926889525345)) (.fork (leaf 70926889525313) (leaf 70926889394241))) (.fork (.fork (leaf 70926621089857) (leaf 70926620958785)) (.fork (leaf 70926084087873) (.fork (leaf 3162371) (leaf 3187075)))))) (.fork (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (.fork (leaf 3211529) (leaf 3326223)))) (.fork (.fork (leaf 3457297) (leaf 3490067)) (.fork (leaf 3277079) (.fork (leaf 3326231) (leaf 3326235)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391773) (leaf 3440925)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3440927)) (.fork (leaf 3473695) (.fork (leaf 3359011) (leaf 3309861))))) (.fork (.fork (.fork (leaf 3326247) (leaf 3195179)) (.fork (leaf 3326251) (leaf 3375405))) (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3359023) (leaf 3457327)))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3424567)) (.fork (leaf 3473719) (leaf 3522871))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3506497) (leaf 3522881)) (.fork (leaf 3547567) (.fork (leaf 3195205) (leaf 3227973)))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3260743) (leaf 3293511)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3391829))))) (.fork (.fork (.fork (leaf 3424597) (leaf 3178841)) (.fork (leaf 3211609) (leaf 3277145))) (.fork (.fork (leaf 3359067) (leaf 3211615)) (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163)))))) (.fork (.fork (.fork (.fork (leaf 3375457) (leaf 3408225)) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (.fork (leaf 3178857) (leaf 3309929))))) (.fork (.fork (.fork (leaf 3457387) (leaf 3211631)) (.fork (leaf 3244399) (.fork (leaf 3285391) (leaf 3309935)))) (.fork (.fork (leaf 3441009) (leaf 3457393)) (.fork (leaf 3482023) (.fork (leaf 3539313) (leaf 3252619)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (leaf 3449251))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847))))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))))) (.fork (.fork (.fork (.fork (leaf 3441023) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 90119) (leaf 1138695)) (.fork (leaf 1105931) (.fork (leaf 1138823) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 9664782352) (leaf 10603446279)) (.fork (leaf 10604306462) (.fork (leaf 11274616839) (leaf 11275395112)))) (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (.fork (leaf 11678048302) (leaf 12214255623)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 12214919222) (leaf 12482723847)) (.fork (leaf 12483354682) (leaf 1105999))) (.fork (.fork (leaf 1695879) (leaf 14227767303)) (.fork (leaf 14228185172) (.fork (leaf 15033171975) (leaf 15033491552))))) (.fork (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (.fork (leaf 17046757502) (leaf 9663807499)))))) (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 10603446283)) (.fork (leaf 10604339230) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 647179)))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270))))) (.fork (.fork (.fork (leaf 86871082516496) (leaf 92368640737296)) (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (leaf 102264245534736) (leaf 9664323600)) (.fork (leaf 13892714512) (.fork (leaf 116557896908816) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 138548129792016) (leaf 139647641436176))) (.fork (.fork (leaf 92369580261406) (leaf 94568603549726)) (.fork (leaf 95668115193886) (.fork (leaf 100066161770526) (leaf 102265185058846))))) (.fork (.fork (.fork (leaf 10603847710) (leaf 13892829214)) (.fork (leaf 116558836432926) (.fork (leaf 123155906297886) (leaf 125354929586206)))) (.fork (.fork (leaf 131951999451166) (leaf 138549069316126)) (.fork (leaf 139648580960286) (.fork (leaf 94569274638376) (leaf 95668786282536)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 102265856147496)) (.fork (leaf 11274936360) (leaf 13892911144))) (.fork (.fork (leaf 116559507521576) (leaf 123156577386536)) (.fork (leaf 125355600674856) (.fork (leaf 131952670539816) (leaf 138549740404776))))) (.fork (.fork (.fork (leaf 139649252048936) (leaf 95669054717996)) (.fork (leaf 100067101294636) (leaf 102266124582956))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316)))))) (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 138550008840236)) (.fork (leaf 139649520484396) (leaf 100067235512366))) (.fork (.fork (leaf 102266258800686) (leaf 11677589550)) (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 138550143057966) (.fork (leaf 139649654702126) (leaf 102266795671606)))) (.fork (.fork (leaf 12214460470) (leaf 13893025846)) (.fork (leaf 116560447045686) (.fork (leaf 123157516910646) (leaf 125356540198966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 138550679928886)) (.fork (leaf 139650191573046) (leaf 12482895930))) (.fork (.fork (leaf 13893058618) (leaf 116560715481146)) (.fork (leaf 123157785346106) (.fork (leaf 125356808634426) (leaf 131953878499386))))) (.fork (.fork (.fork (leaf 138550948364346) (leaf 139650460008506)) (.fork (leaf 14227767375) (.fork (leaf 14228774996) (leaf 15033172047)))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216)))))) (.fork (.fork (.fork (.fork (leaf 16912449615) (leaf 16913129596)) (.fork (leaf 17046683727) (leaf 17047347326))) (.fork (.fork (leaf 123159530176596) (leaf 125358553464916)) (.fork (leaf 131955623329876) (.fork (leaf 138552693194836) (leaf 139652204838996))))) (.fork (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138554572243056) (.fork (leaf 139654083887216) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩,⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 0 [9, 12, 0] (by decide)),⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 0, 24] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 43] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 11 1 [9, 15, 3] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 15, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),⟨(m.upC 11 1 [3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))⟩⟩,⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [12, 6, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 7] (by decide)),(m.upC 15 0 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 47] (by decide)),⟨(m.upC 15 0 [14, 31, 47] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [21, 1, 49] (by decide)),(m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 25] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [16, 22, 26] (by decide)),(m.upC 18 0 [22, 26, 50] (by decide))⟩⟩,⟨⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)),(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 22, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [17, 23, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 27, 51] (by decide)),⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.upC 19 1 [23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 52] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [20, 29, 5] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 29] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 30] (by decide)),(m.upC 22 1 [23, 18, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 54] (by decide)),(m.upC 22 1 [20, 18, 30] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 30, 6] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 22 1 [18, 30, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)),(m.upC 23 0 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 31, 55] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 55] (by decide)),⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),⟨(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 28 1 [29, 30, 20] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.upC 28 1 [29, 20, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 61] (by decide)),⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)),(m.upC 30 0 [31, 26, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩,⟨(m.upC 30 0 [26, 22, 14] (by decide)),⟨(m.upC 30 0 [26, 22, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 26, 22, 14] (by decide)),(m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))⟩,⟨(m.lowC 30 1 [31, 26, 22, 14, 62] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [38, 42] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 38] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 44] (by decide))⟩,⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩⟩,⟨⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [43, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 34, 10] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩⟩,⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 59, 11] (by decide)),⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 47, 13] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)),(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 44, 14] (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 43, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.upC 47 1 [45, 39, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.upC 48 1 [50, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.upC 49 0 [48, 51, 53] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 0 [51, 58, 34] (by decide)),(m.upC 50 0 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),⟨(m.upC 50 1 [48, 34, 18] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 59] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 37] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [55, 37, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),⟨(m.upC 55 1 [54, 53, 51] (by decide)),(m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [54, 51, 39] (by decide))⟩,⟨(m.upC 55 1 [54, 39, 23] (by decide)),⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 50, 26] (by decide)),⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.lowC 58 1 [59, 62, 50, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 61 1 [53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 59, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [61, 47, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 0 [59, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [55, 47, 31] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 3 1 (by decide)),(m.bitC 6 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 8 4 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 10 5 (by decide)),(m.bitC 12 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 13 1 (by decide)),(m.bitC 13 2 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),⟨(m.bitC 16 0 (by decide)),(m.bitC 17 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 5 (by decide)),(m.bitC 20 1 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 2 (by decide))⟩,⟨(m.bitC 26 3 (by decide)),(m.bitC 26 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 2 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 43 1 (by decide)),(m.bitC 43 3 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 1 (by decide))⟩,⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 47 0 (by decide)),(m.bitC 47 1 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 51 0 (by decide)),(m.bitC 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩,⟨(m.pairC 2 1 4 0 (by decide)),⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 26 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 26 0 (by decide)),(m.pairC 2 0 28 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩,⟨(m.pairC 2 1 41 0 (by decide)),⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩,⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 26 0 (by decide)),(m.pairC 4 1 26 0 (by decide))⟩,⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩,⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 26 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 28 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩,⟨(m.pairC 7 0 38 1 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩,⟨(m.pairC 14 0 22 0 (by decide)),⟨(m.pairC 14 0 26 0 (by decide)),(m.pairC 14 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩,⟨(m.pairC 14 0 41 0 (by decide)),⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 55 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 26 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 47 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 26 0 (by decide)),(m.pairC 21 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),(m.pairC 22 0 26 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 61 0 (by decide)),⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 26 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 26 0 38 0 (by decide)),(m.pairC 26 0 38 1 (by decide))⟩,⟨(m.pairC 26 0 41 0 (by decide)),⟨(m.pairC 26 0 47 0 (by decide)),(m.pairC 26 0 49 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)),(m.pairC 26 0 61 0 (by decide))⟩,⟨(m.pairC 26 0 62 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 38 1 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩,⟨(m.pairC 28 0 47 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 28 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩,⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 55 0 61 0 (by decide)),⟨(m.pairC 55 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,46181904453645,151736094461966,151742536912911,310099059052560,362875617185809,327692318838803,362876690927636,433245435105301,362878838411286,433247582588951,433251877556248,50583172648987,59379265671196,59379802542109,332092513292318,340888606314527,464033908625441,340889143185442,464034445496355,393666775060516,464035519238181,85771840229414,94567933251623,94568470122536,367281180872745,376077273894954,376077810765867,393669996810284,499223113076781,19596021806,23354118191,27649085488,55572729906,57720213555,62015180852,53959954485,57720410166,62015377463,62015639608,57718050873,62013018170,178140481753148,195732667797565,230917039886398,230919187501119,178140479787072,230921334984769,459649822396482,477242008440899,442056560644165,477244156055622,512430675628103,28725579848,28722958409,398961164933269543421546571,55572861004,58794086477,63089053774,55033827407,58794152016,63089119313,63089512530,63086891091,34536232497912903700565,178141555494998,204530908565591,239715280654424,239718501879897,204529832726618,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,56109797486,59867893872,64162861170,55570829428,32174977212080062009461,208931102888054,195736424386679,208930563919992,543217001664633,477245765030010,472846644777083,543218612277372,543216462696573,208932176760958,204533591281791,208931637792896,490441517404289,486042933760130,486042931925123,490440978436228,552013629591685,34536448719079703908486,244119770468487,261711956512904,230925091967113,244119231500426,512434434576523,525629111111820,543221297156237,512434432610446,525628574109839,508035312357520,543222907768977,525628572143762,543220758188179,244120844341396,239722258862229,244120305373334,525630184984727,521231601340568,521231599505561,525629647851674,525629646016667,516831405510812,552017925083293,31947657374,33021399199,31409672352,31408623777,33021464738,31947067555,31946543268,31945494693,33020809382,33020285095,33019236520,26576785577,66311590058,67385331883,65774129324,65773605037,65772556462,67385397423,66311000240,66310475953,66309427378,67384742067,67384217780,67383169205,60941766838,60940718263,56645750968,302267762492004626020765881,274910391472314,266113224183995,266113223659708,274909317206205,274909316681918,257312835670207,547622563254464,556418657849537,556418657325250,556418656276675,538822176313540,538822175264965,538817880297670,279308438048967,266113761120456,266113760596169,266113759547594,279307900653771,279307900129484,279307899080909,261711418069198,261707123101903,560817778692304,560817241297105,560817240772818,279309511921875,274910928015572,274910927491285,279308974526678,279308974002391,560818852565208,556420268658905,556420268134618,556420267086043,560818315170012,560818314645725,560818313597150,552017925607647,552013630640352,4107749085576597730,30507002302834934255472677865918691,25962752060549764190518612958613733,25962752060549764190503218990452967,3723878398533908715133967536361,290175846595386507745562859,33945864616760112255214,33946116849130403926257,35421892403824187412724,2416744297419774144179768430837,295012731564574974149791991,162181069680248262223061613017412342013,2525699939344351588941450088703,25962752079892577304352679485509889,27451673835331179581700,295005647204103767823323399,218841991844292096164040972,25962752021863695240977312612389133,311907879299243541086212367,23909610725211147211024,2416152850,4026765588,6174249237,10469216534,36780085528,38390698266,40538181916,44833149214,3490025760,4026896674,7248122148,11543089446,37853958440,38390829354,41612054828,45907022126,120960507810095,120959970414896,120959969890609,411265941475634,398071264547123,398071264022836,411265404080437,411265403556150,391706724319651455163306295,31289353326164871090488,33650536567599693697337,394124871286943072905269562,33945864629959086248251,191337842970940,200133935993149,186939257491774,472847183614271,481643276636480,468448598135105,481643813507394,472846644646211,481642737668420,235322603573573,222127925072198,508035851194695,516831944216904,503637265715529,516832481087818,2525699939344351588937154498891,2357267556681259372349974155596,2476177510334501902959958921553,37635807919851809476947,257527913381994995692802391,2079954478262363281442927645021,2079965361398734984301899256158,276870726549865660946780514,3179184782133857213496648733029,170161711527151807254271022972762591651,110876397989,114094936486,28558900489821163078034899138744743,461828554846805744978694569,473913975381508598435877290,2476177510334555939557612818859,494455678061052546466845101,2535607095586705494856107430318,2297839181240535331792960917935,23041778044314926414897535674814897,2367220645020199975997378335154,295012731600610359648588212,2060145022143449308805405741493,2139382855178826834701491671478,2476177510334592010144664064439,2436553755900015486631912182200,116241895865,116243075514,2416744296976998214624686019004,2060145021258005580073207730621,291385511383846930658562495,295010370147117758516138433,278084965896596592349352387,19797493857452180194914308276294085,19797493857452180284986300823704008,2228553225847193157073919119818,33650536567599694778827,3268312835528038054057002471885,291386101679666085457367503,126291426936989628764777006963582243282,102823137748,110339461589,116242747862,2416750342639168027681126224343,102286266840,113023685081,110874038746,101210362331,112486945244,308311653576219430940381662,30550979072081988686305,102284431842,3773395991840173693419877044707,696981374102783336584288512231770890441188,113021522405,110337495526,1862087914042038434918423728616,478750269027835068952154601,3723878398533872666537954611690,102285480428,3819501137640591854,3070237586602510439716137669103,3773396000105323967912179667440,696981373615926277934134157719443315626481,37783490022612003590644,466650384209916075448603125,2198811231504886504404969624054,162185370026511246986551563982979011063,113022505464,27747218134252147839482,2535609513438380717716632736251,3783299521305122794240196153852,3783298312084155274431668621822,466661010831688777205092863]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 85156205005513858001325813772611827078585949339113609111647299634015203825520788825421857706172765790674167418745654787103540649334737344572125494858946302955682144411625499351873748578342321385960742209105673852484467159450915659844255169422573597327735392184446192766197204050066857569921076952001332151248815325530437531087778959510083982285097688192281559853071576780522823560321900810489369491244102618952894768293875370785098981977197288523362797180043768709095500756617673637159362376388207075734573122429469024620402914870954093396506723284537537762962374506219795985250273328532948090074211184764678176549088809749625602760730085041730188140166979318609085140778131207325538641062280968387772502317276608465619992323824741109803820985844103193652566933681423762824536542157185833930872846413458620486786241749057917561418573908561532377818076122038496398491552774347157220559631755760363756315720716946249339995380471601083887944547781767190515109714642867459881272680603970398422195872773182132422881928056770671965575756697878881522733706558077570947798164587744326715735072997350942440263007762294561440905468665665100658797496169037996140021802304708676259622114499203248332229051130107673930479473715461169413015099067192078031482071811047237939642104113509909980042854362288792710703386452391929387433411197052812267458852784084050795546726429893506222640306069414921549681873853680936163829304907002186298223912705424294904348232205107127958223584632942905657611936808009374750789696519606939642104544139107575696778880861643319761086187260837314813827033488214393254509077472585559969050708448797724529455458683130401740378464106861735375349322254670034269694723520843434286875816440365257657898593923552918549815894313059768513853645910196290101325041484110010523461410385622169088884508762076398463082577736020606464096629264436187592389264476594416620072473712558795139457030622879523919395874104563844434563269891838525229853668652164485455831799236191106452603477275735293557298640954610924342480387322441464796056948396065471526940611593077308182031179983232722680210148504223952729714107961801149050715814285608642717379560899100270146472492498881214120227827017740700591497425214333175319866530176795144268338434586046225706479859333020603339773811598881251492689988758259680725243950743994342044199807742049872461160908767503136036072671378324190665160153175762188807237364906428935397449793447732467560887071517349446317998138395196702281117662374040558667652335646185196179493248421941068773220390853227178753113511294604330520359802263323335728884383245730186210136179594127302440467929009518448119509058428642174136305696858667005753241654208026089077778778689248084612433353141095916871439005987312639706125664021919810581559559327283622913124040829672864201156617543183061688207449222902823275066407586674887579434264239559605179013759219521423654647481273779503104921537075072995642704920394499541121766807058000859386901490185708428950015236479688193109917193644620370883421791347336396748508037727932400356385303388855719942564597553299517057806302378075257443092836081803178722124677504692324484689228359849094079193484387092885418196111525099141498335763605530962415147111211158527746308280298958380254925110745779950458217301457943571145383095252119930104199805688974812458218880917967778844163154227227028843048549828896902847385559648046174543065067672948311286583591924051488977921881652891580051988844224502168632461727937304676568068526481717439470525442753485210506227301641414233551990050823211922718502316990468208438712860453693072240712055830322423490101895527439439177462898171418221225079861439437335219393546122381165188936014542122108950065401358475997519972040910694243036082970528901108067362374182189004682363988099836727827727300058737799929355240592851088834811448319491092578161289223742614218418394792524401981892376711245812923777566105465510813418568821212760941260729178496020732604135576994320446388922063016421039888558534831478896815091548620225794415062270966201426539607671924250280466405396397271110613855896400442477759903192589586619321405502288490357415253252179157598261166675506741881317685537478392048136260262813911484383786684336134881775261572371917291977218696675330)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [470287788290532664729211392,470277161668759962972721666,67797605706495997883648211980384342534,3070244840157428127491185906183,102283776520,302266581756288517379789321,105505788426,3723877189608053071708579172876,461828407236833154376339983,3763492480381354750471275680274,10304702164991478401066422056653331,111948763668,309522645611327497235796502,10304702166201142054406405964435994,37783526058004213338652,37192671763905632932382,111950074399,3783299521305122734857978090018,2139382855178826834700954407459,284130628156466261864092196,114095002150,2228539926482603772240298644007,284125610047548079492993577,295012731672674566863458858,3723878399419406515654096589355,2357267556681259363553881133612,1881880445346907620353327534637,101211345455,1733320387077744279796490441265,2535609513438380752900200043059,34536232493505190302261,297430878405763610013012534,2535609513438380695726400180792,309522645611292299977790010,1822452069906183584195434549819,1733320387077744297390018794044,20771713137710892578834817741558337,19554471362786811105982609728344642,696981374102783336584288512231770889916996,302266581756288516842918469,37488324078818037895754,309522645611314291016176203,37192671561571062813261,25962752060549764298607202233389647,24501695552863879513411458949485137,101212262994,29856974740725743986936139547644501,29856974740725743986936144111047254,30830530399284500837764638853993048,25151356598886822673028006196384345,308312391481982579375968859,86177976924,3773395991840173693417729036893,70456386216624323759461067773664432737,23041728506159402222755218484400738,111946928739,86177124964,115170382437,461828554846790351815905900,3367340786149004507199608328813,3783298311641415349487571767918,30992789678531565930457468298039920,30830520495764186554687255288386162,4288379048182891887777912722045,101210690175,479958604479581744309408385,400169500385016218778800770,70457359891139638563532955323616924293,110873776774,33060294644285462057607,23041411575373539355751948296426120,4139826251733796487500073276041,3733781919438559667073520112267,696982703574227489305465605738508566008460,2416735828444972180940004954765,114097164942,115168154255,37635771961429442106001,4594210436187886227,253228318989209752806616308309103350426,696981374102783355927101626065835537732251,272038859977999495234589342,691534197451419366315262964140858274222753,195868859424670205243167394,227305210955793596409877155,276871759909884336914338469,3733781919733707576651456385702,3723878398533908688737902826153,3763492480676610742045980365494,3783299521305122734856098255544,3783299521305122776637540635323,102283252412,3773352469772257303688145932989,30506011840789780536692826153063108,30506011840789780536677421982454469,34156776173469107190387181735416518,3367345621852282965716307153607,295011403236850093464883912,102821302985,696982703330828645146361929322973008728781,19554293094585450660513369402807004,3783299521305122770042350047969,2050237874166137399652809347810,3763492480381408725488492253923,31289353326164871647972,218839483087098071665021676,30507002302834934255441878655406829,1747775317240073441326516306448485392192278,25962752021863695313052498299491134,213351479155282403686396023352931914566,25962752021863695313034906650448714,2139417919635784194912359682927,6277856086176930295618394413636450324634880551817994736496,30506011840789780536712618435154826,1897365578601046865400799086588070552424993432388011087349435179031435913716470691,1742383307688740358955327657930765736088513,3451287882127957103963329153399198362914330818975062216273636812035071]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 49668647304998336290278848123420139796990928261051072285838853901301068791526742341050154969618294548926481470940328944150433734536400796909239360814337017479078171337880883998697899802949745384933571256399552960307489940778252124961647346746009460659111079557956081755553044316479503297052107138781856875544390511493257451747829888640669294163211910680223481197408476061659967879875872372629526621994772143098649361724890119921755411808729983973537411348803129519377186603254892306468179993989835888039247589961275453631489232209994474453769420834205482306661283620172271553243529413707174706501694423424482018104241423453740692556564244261298777183572267848019497694685733963156400234190931362302974507088398413596291135451680648236210164433202020957027835340385336568738399009522023987001887053218048842632568359313428340728659666392868199932000375550333091934684880890427961597878741624677434135919977548398984649224765278662097064775539871970870485938990885333110314572073863852885967933600946674334053826397351310491439254691483703612528135178352524277880459860517526110150344343891130873633543725443752042019044816879717083555064419084424448826542993683693448505596703577054265527114482037196794324913246265707777719774186473278377664971698426140639464436765686319840202274635588358841926893679225816732885567069137758617774957985814519039120103189730922220566701062789900128794442213942596685165554581221617494606580270364576351313563775543742734964610454206807014936218048617977097519328340535538840319170592114156752046752401451883790997344123207750577728400138024020923975325907924146099867109465367624882184575186074346193777145985953821287641402139006920689568941479927771228175067958591229941295953455671383372824712394023246956474111368046272206914947594053269649362763483386728074491006019609778120450416653244182182295972910809293192968189085268538786274260164392424829327942859624227873937287231509367830940146907184152019633370333596552168578569810943209131070222564189733019770297613705934949762029964760142219500475643651376900323246142275372119255966535031290696430584326190092602007778025261174541909572756990794253140327240641806287880304707881365954228961803503317820994587358651060785413411949957754877304931694620117066256712176219644182093948669406527367594848716137260794567114690694049375526897397770877429099941917473936656540769514182896105781695761596043091014012310868957384280742989192354626649524068553973232913080208298452195595478942457023385243253165198666275573608687054022412306093657821184132897085345778538900148338170170259154896351031316676529926638647061984058777514312452739856920611642492338299913259538925527102151774786681036042470484905333982908668003814104579197871687173118947252251467876351241942008138600245944450866483164284539445341503159383089728115518741594265445674926011671737514320961704512519250464447102894333068108103232787900094848316075468672152266835367281269836638982072694458756713419224939226508274703430259739712916626167286239915135478447009227115795320160310908037944608830918223550016064562418657594617880247393489414800047863737679253696674914277492727111823093514505348127793452525901880915699162374609356530897222018699825894699687913233824147247218389658178410404519774910108203000737245778114801237455806220)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [111947453449,162184964378319173067663356096038966346,374776154674522877107835983,67798417171261757632956485501488141395,374789288864391952952661076,3179141250915274771736566305884,2476177510334501825987165656157,3723878398533818651929728488544,114094019701,110873252982,3179143669062061910572315120760,3793203032468739777818263032971,3179184781248251330974113830029,302259497341767517918794926,109799773380,305892030166741407243736276,461828554846790343225611477,2416716485041508486718147040487,249922448552422044946299815446302037227,37339633152170875229421,3733781910583041515824864040313,295005647150053978173773178,295005647150034184015811976,3179184781248341394178352878997,766323411707153482201214970933031665979234128327775645,23041728506159402222755220095014302,3080149569840360739476367480223,25962752021863695313052503131985312,388084079850297972158829985,231611346997318608388455587757340555119402807718592576436300043260091425527204,305893801864919384413312422,34831632655246777521576,1897358345240225246923065028708102530253480191345620296090678692390319629479613868,111949288877,3723874771756071478709736740272,3624823851101936661010415195569,10385831803401509767735200621303234,18824344290380910050531342291867077,297428516934256594264888775,696981374102783355927101626065837685216713,83086648750900355681845256572353123787,374784271350003903954097613,287123632921345234632269049637967238608,30830530401702795198825277953578449,84416120135595684984141948115236296149,489630011036498777707058647,84415795448678549124482310457865508313,3466348180898822679940456748507,3723878399124258614864468776414,3783299521305122770042350179807,32470161148251430589921,99063207394,30992789678531565876407676504610275,84415795448678549124518348053125010916,454574999821002989960435174,29856974723800339718409370964760039,37192743713720954689006,3783299521304906568672933287407,85080896283817780883480220993607144944,30992789678531565930450872033056241,5709682307680071592390374242083761383137514994,3733775873481043792651267216886,4169536812676645614097652258295,23909826915584906827257,302267467254038449236809211,4576057476125529597,307094608108371947339879934,295011108088938300936132095]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 627119163717669292055957902017010362016403869661563943365067430533029225060235292680354509910683730124224190169881929204469171777522876635149169332767569149800850833059246446380281345580942841306835038857309815805652186463083375900254274575905966762825617666938172066239670216593899730388955404185371204916943169021339225052586091005493196529233480389840959049109988998801232678049501513548818276235221875796002100845152976113740778322113094692050589553689403424965915987729367694777277065431245023518336938109892282703184896346835845795440308101305564091761040205245177579585015452792297589472598027209119470634628889989477126550320961995675916299707949472484375707836195817686344183411176430766344486214963518164345691236988671038688771263213598333614637910701940168451137872771424058646789748959785912800086003717129971293506538768308516676888964276964251741628528625426635074324264776693656049762725319773141243599078651322286228879239285554740965145355788966508257967326691306514765909228385205783903563184400069537762332003068024154482227999631621718858939202477556850217042598862794017986936753970946904928843183555573319788639820818170483819601327464335085867520973178108939774358555999493222123715572780659204542076100594751568357455680116469732316435660400531041443796027247633879430418859249250193327775760137304297827445555655834161393877225266842824252872849913605841310758627063864633355082193580923213968072060916634419898553521083272440880996259563567991037751454401809589058777232845312956299261600916826047831269133327639346302421201910205257849221523913011810316995915191730640774271709481832718766194218073580816992318003614637680432560433200759962911283058376338847894097614385954025840947698458219989892232464186542340190049153276997048879903400067366360744166419588976598512217803658973813650520658313158359508920390991572318594735405723986876102588746925644206017240412921081893579566455244600257789910340633323953638690519188715500392129857388596306279464152817552743214243913173226323879913782003314728515861159243004389916062245801271348650223294398108091081473854167323520049432630508477928890685548685345619106192680973997292759202197661320880776417410792734409373137454899169603452563715664020871781634031147991458962359952411925447974487668839237205160612482256618310509566500747843333050598721174389343384809671736193002491274352915070335386586290228565641848255305970172361085740577339068870211741220336958875396006965291046100065380238351059031258570488031682519759736495696555943884962479596164393551850397336670781713096291234996925641281637067986026776409658177200699771467538499940850897614619011593507981954062016041059530963021167762943131970448436496733327610377476823062218395080185807625938794216878713669561985533177201882953960091883147936798160465641581701856625743823461368875352763582343847331626245584579668320626194844820513604812956685786220058925080536267970619779968857014280061048705787335146285746359895491884747757797844583511849578807619838738578979726633570361808975027395161326202101453680830977124258146569572945981462596358286828562031296515006)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [29856974733472189105270564448540160,30507002266568192810809319411684866,33649779844097590302212,35420667275173707650566,26861378024972473800200,20284846164662158320711406885869067,696981374021574437365432458743059357406737,37487062721259958670867,220050178208687569570338324,33059484033738884519446,20122527447360128641001240997893658,4540129834176255521,23909772878986988361250,32321614270791040505380,304676756469138290944415269,24339961183164980600127593654916646,696982703574187872805471228394173193688615,3724005336778040008708384888360,3724005336778040008700063389225,25962752079892577412450068075025962,37191554706249824998956,102822352430,3773395996563116707419159270959,3763492480676610709047746139696,37486702611429177890354,470287197922664710911759924,459410703171527897864082998,188757921339346687894609990056856131129,25962752021863695313052498836493882,85080896402675740690495679971961869884,680637185043761743939122031412482794526269,304684728561435151883966014,30507259758095331026126583596062271,270826834600862953365214786,2416724951802412891149093475907,2139417916241583265555371267652,374785156793719442012575302,3783299521305122770040470345287,3451291176351585448823385237719211660152831096056796679338472676169289,3451291179766843771252462288551080392929939256934248951733021095925322,3451268136475298053580233181296300125707119758599903736688011302049355,3451291179565853904090313108409913039196417658026354282661417159923276,3451268142502051407205722938841357236289347899724235412543330279396941,421300393881410580839545565540890805910338306414672729691959236174,421295371390864625917745179696145009441842175579622901951406970447,3451268139488429498184654081355931332446588386845786248962785481234000,3451241811214865812642120588643734939637681613980827671942572217898577,421295371464463322898900142856639921650043254712437699364244067923,3451269786800914682900888080319041014950609583806838347938249478936150,3763492480381408751883483223640,32174472690159777060441,30108185147923100735066,32173968282603196323419,32174472685761461818972,27451601799733551109725,33945288098829181195870,33945288098829449795167,26861594246142497986144,34535439789602838222433,27451890065298370401890,34535655962384952006243,25385530408289024743012,30107896891158669956709,30108185147923906336358,31584104822205691008615,33945288085635041662568,31436639013189729228393,285340291935891636538873451,406215605132538870822868588,340930363831959589640279661,360275538129070279925765742,442483380261475680100226671,336094069753274360757032560,319167042423477278177629809,355439244338615427194230386,423142632894712303955416691,423138205676134613663028852,308303831273901293110204022,253902021312832249476519543,406215605402765844656952952,406213243949297436000261753,1238086331854510674207962863226,28272802091830602097881019282186171008234970909382191642777186783722378886,1257898213499540007081870235271,1257898213499503969488221247112,3763491271455481050856539723401,3783298311641415378067088447114,3723878398533908730530352502411,30911660032861337989466484223645324,35049271596843900279592537636476557,493256788495342665231177358,493257378863210619048629903,4090272371908672979719595071121,4090301392622498481251604567699,4209143638755366494641562392213,4248709354123799555275068380823,105504937624,475112864947218479671547546,475123491568991181428037276,106579531421,484794307758040261008234143,484794898125908214825686689,489619974782594029768021667,109799380644,109799249573,109798987430,109799904935,421296174957978442649712852368831476794356551407957311929644390056,421296174957978442649712852368831314475658600308895667156476139177,421296174957978442649712852368831314337009315908933076367774226090,421296174957978442649712852373483855909242171569802332429630740139,421296174957978442649712852368831314218099371258584418631595431596,421296174957978442649712852368831314416237478423197413961318176429,421296174957978442649712852368831314436044519051763498359704164014,421296174957978442649712852378800767892381835061417560670752118447,421296174957978442649712852368831314218099371258584418631595300528,421296174957978442649712852368831314356816356537499160766160213681,421296174957978442649712852368831314218116297253112755552120641202,421296174957978442649712852368831314218099371258584449420874389171,3451291178561125229747943334052516442838812205287170962202508837951159,421296174957978442649891263791553023591454115586111501772493067961,3451268141497322732863353164483960639931692918503148300341763420100282,3451287887552010587335859024114151328137782432774811128958383754745531,3451258265255759402186447686692580408445127008238546650742508644898492,30255578934535570724541,34682797512225863112382,4863988760683452097,51426725787409643830695983878032903517172290674650769110505156,51426725787409643117061246494739332534093208471492692869551815,51426725787409643830685092847719273063236193196240261060925130,309522645737428285192541900,32470161148247404025550,28272923426401953587403190900651771030778433942431492778368112738903693010,423138205676125801732085459,2505892906980683546669371758292,2505892906980683557664488036053,295011403236843491831715542,19797969280834683930489893802907352,2416677798529620899475105158874,295012731564541987458782939,35420883269812655396573,307094610216060972338845407,1897358344798378651370024236398332735620165112464213731649878388240653650681042656,2080038451905889861829583647234448985888482,3451189146832566700124077309054435607312214909821181872954334453339878,24795342688717003560683,305893801810869576514279148,421295371390864625917745179703456006995741342672016729934631180016,295012731618624756815861489,2416750342639167902335458449138,2505885652983043888964101576435,3723878398533530386369204688628,3179184781247963065413590030070,3070237586602510439716138194679,30587141450182345047163192283666168,285340734711818994744170233,3451222058932410220449399579863097338669228007429443182790365649213179,454590496815459948310566653,2060145022143449308805405611774,2476148492572930182314990343935,3819512132756707073,2525695107773648276458404779778,30587141411496276169712471592703749,2416739461273719756116578146054,37487134910811498944263,2476144861072528324441068771082,28272653800604195296724708662487790948074459711915879266437124366565021451,2099784488924079751188455757580,34240472021809630517006,3451269787604751581785884014772103174264654941222188336544691012933392,37488252071820866033426,3451258262443323570623591687494117329656167964226465946973103906002707,26043881732822558899625518589286164,34240327906621554661142,220051213280179667255105303,1742414542274605278140960888175974121740059,252573927969500865359264574892102457116,388083340809480362934343454,3070293205897184004040505759519,1897349295007214044812182776102932253400338748091159789341308539886053154582173472,25680461966938727683874,2228560484715800079741590738727,455783925712684010339964712,85080734133505068915752721102109677354,167502525477800362327216208234809530157,231610021605867615746807689540368192164210678116827662688276677914386378954543,302267467019816075650635569,32174472685761461917490,8544917889195977309465323496955261566054631000720589381338797487017381071475987859079525506651955,1377629194593401295419422526826369738512183,2416739461273719753907621893946,696978715322273227600782983254887592302396,37044413121220783445821,27156778182317086840639,2476164203885642158507327035202,2525624985795799388758018594629,162184639830051325739460439622682810185,3451189146832566694137766602547057254349921835015286624439236710799178,421300393979502268076375467232530940224204185642486012711908841292,231612340929682260262773036791236049932405517387421938441887555090862559893325,308312391481982578569746254,308312981921943310526551887,3723878398533314149815147075409,3070273862641348312204681221970,2337456890013122228009368131412,264782796933714012697237334,2812787166336308824630218069847,308303831273901288814614360,34978161647371867461465,2238410805652363463629657446234,295012731564508993519982427,22068053988433240810523809204868956,411048357058066173695498079,696981374102783355927101626065837685741408,308312391481967185406957409,166172485670591416561234960056685762404,218840368692951995351570281,2228558066273847025726294824810,15543137330317209006866709069268811660431867482543307793714681559593424188545310824301,3451231934370406431326917208052535278876023311057745579342689811208046,85080896402689045958799755536240187248,304684285551311819914483569,443691420259010822885676914,229723652998950395410487155,2387020430027524740010880538484,10304702164988673919436088834692982,2416730997464582686614689027959,2416730996431510964296309413752,3842681951956134581177951197049,307092543226093552830650236,2535592584787124932813792483197,23041728506159402222755218484008830,3921925832277013384419533461376,32173968282603196487553,34535493832798366832514,421296777952114781873739041060353123171947498350089536703376037764,37783490024808610928518,309522350535433726526887815,231612119898528242028041746096958792370305480738619808901530327740515450001288,2337514919485481402737951381386,19148892559436573398894741836928907,3451292827480818213862801670507530904962561966975601514506885033531276,3724005349912121789189585639310,207960035433521264924563345,309522645611320897482626964,28272950386348419453837915676491520949045208845252372453389324120344139670,309518217924197287228905368,696981374021624002115848816784934402693018,3451256621960987091123055702794599509975988420658811782407946272413596,4107742508908418973,3451251684643919689110292287570937273065943365392703255770385745876894,213351479155282403243602101392794982303,28272653800602990411974535816510861125500747585361813722998229330165667744,127329077423473670273250685322663817182496079366222983375418510352067463997354522526521256,295011108088942715088803753,2535609513438380746313332135850,85080896432399607344587011642351163308,275661947511497510402856877,231610794817167650717861313677249097362657589631762386996412956221064338118574,45677323562231731524274072920384882694458347558831,291381968834106118040459185,28272802093475303235163079531401232425674152781760972799637085358272714674,261155133400569267364337587,27585275530803593029029814809532341,231610462913188531788676108846426819369418067957777274933240503835052123002808,37045314008291889780666,2238421686427551918456736683963,5397357526731373475494443725714463767805499324,295012731672674566862411709,295010370201160965587343296,231611125993114662588131251144932272019451602848036829834159201430063243237313,2297893588806168727225953851330,309522645467177112707241923,231608254516120529820282571988501818661486459547083237320013531449472274307039,28272141499080110232917505573572858773271985063733353909207786428205799394,36455018197933184128996,256315592694814884812986341,224885882604043194320361446,34831632655242214119400,2228552013231916634714707073001,1897355631142237424306230205098075508577707171499897069957629744412145896580356076,1897358344798378671118891065830258474461993736814016825997122631082731898326128623,3451231934370406431326917208074318667270946512382893169446564098119664,35126023839124121130996,291377246251610991758809080,32764840562511371802618,297428959638095568348846077,696982703574217583366856150860193460918270,46407628344210487697442910951164259734421637109759]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2119554165625880461380047474114245243850021087199146743337448845473063798514246466247267996012437887547833796907200825236831569587961742982361995212718474475810828987754374124485410619580461027720460989704939196569530741181087877301682639852933140253351046559197982749805591608552589772733104470368574849493384865207903100268727886634647787503680695895417035451870806878622634899104651158221740938917143955241436540481933293725498075959359434768320137179289681527002655568334756835280758890672511635652794525982085524698396589804083700257014009823803357008547164493717077805192256291655754454281876505312822969308124285909518522118918979170575153969703897052551418493703972029944569007714126758657317203703984666023507484590775367710680074498809462734066583479384736466912118954396760143507970170446267949774117875591300741889503039351315663103109637256666174571973800250276448750235941714176539374326985128567658570629326149117530483018072414359261816020157097989338405014560245266220100261001297495316732797077683154055324735161485916000793152575699994844390820895212838223825735774143472148969767620369993634868472809038544752254351292086682616683520538336900117404979280615469618542202564355900549943629193717186803787334747577843360971077477951874600788449373116539596296421481588911080512801505285119855406014949092327364652157676387363913430950817804712415039759571798478775087182357251400571056666725098898385237428474462483540688033846691103667178788922322058882151433661518119448246911975716460490452459645171157775096887386171313134439672053120816607690616449263200293309220398249216225650374017615944732467679257187250326817250994791502009422637009233082585226508718220583679368578748068577266595244813618170471483182952067112237446932441318343872845638368840221036467513794952535886151660436608060348061313135206383694164886567490816223283840115594753774221496151913248384757100371019226975156124188651648435695795546656199726083267905782538947275601697979103757091841233652337785366513222246229125149400540553050784946952056766436468960103227941598094091137636305044417989082775812605384206766943675420949311198984672555660930556928431702742112440017236756645540708301471085004087107344050201119775707302116841451788245272340133696761484957670864650138420160235737320517740977690107340634378423583047104385426971668613209375602531228795132141140164463170361159504896618040139370734574159939716527130845948433267134207159704095818668649806524431761753605726056970501049205222758133175598313641918180098243324379794771326171877351038720708633237103981328503086881906215051814807320495640542326043658488365692449320436994144697693731205544935202126353629553978683029765009990260430527789936284704172177490351010843000982179847667920096544730421833559633857086301515022045375285730177189346793063122301204070069446261654145610667215483158670158863534024368331946379865798160554856319249743352951472616810723998321396116730440759741788320904236861628361468197036293570999244911641266965547135102314913596538866452768798892160360254824173722931137823944542977233370179438767832643022770826577821824122281898652738171953671639135330084651121900532029633398778486428369499584592344648934573110591583053660875198132953978265665593595151708977053456115944163061800111393199604356576046641905698666601246058530037822810657670673534528270446071568019763954973525338192951838802380275341638693993879281345383368828137286110027073226949945807851456930376255602560704948513034328756162080546426966642553196325543510975171423159123407511585823041053736664758261026762531637919683453102636666452547880461076777670608455212403926315228242964004211465914729446457229742022144121944301501902520141095821332025523416635632339492745633047096537412854926037559390596052469432520637184340234943944758800633828462424197650626524044619121395422839962885014502569060444014392377461448512739191324262567036341306487193416671764301817435164682881527167296340191419455868123529978642212762934541722611543482282639154109467158848962641725060949478813820147614)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [10304662541236600580203819610642453,2357267556533577324573147830294,28272990836141246926188526748555913898982019947890986916460339428368226327,2535592586705766480249178593304,295010370201167567220512793,34978918342278345529371,23041728512206245164304390127392799,628608254103506612568437919512816461300472569293975172124856490020,309522645467170511610943525,309522645467163914541176870,25962752060549764262578405214033960,25151356650877569018342764038395945,35569087794527936714795,309522645683378491520423980,28042438110221288937523,35568511494295473494068,1361287663909043520254777381361671472126006,227305653569584767202826297,25962752021863400093072132722432058,272040040677724198036314171,3451263203979314455663301285862431486697557378193857774223661923735613,290166990302589735440488510,25680714168521618856000,35420847241015636498498,35420883505112438839364,1897363773104809204677009664057888168221219047805226258895976871011621344149149768,290167582453918325531744329,2535592586705766480255890495562,15543241088171349110315763110074438567157444259283272403424347968548868890928503232588,1897368296233308528838182338792094956208610700856589235109044765981230467224868943,168822178809387606603971444087015479377,309522645467177111901935698,2357324384901662488107598420051,25962752079892577412441265270200405,14929656121781454110424799922886745,309522645683378489909811291,1897351107351103057571928772479820166636294853630369676959364882393524137580468316,295009779833293012843763805,3763492480381156550297638574174,67797605706495997293460516603259197536,28272748175228276984746754388518042061821524415666448464238489361598814306,2416720116099134423836301367395,2268172147088005049414071228519,2297859734160186512993977931880,1897363772331557471306064786290261584833296943537795207933963189478978469512517737,309518217906306064357267563,20771574469083680060920092544735340,461828554846816746537982062,12668184528524910303228823039362458004822038639,290175255524937218701301872,29856974740725743986936139279145073,231610462913188531788676111841408915821742209465585613996940399949316487026802,123626479682905264308842688850356738164,304684728399169200084916343,9367738265731277411833979673708073549715410738048250157177,2129514395926921905593511450746,2287990063768852693607158782076,291386101481408735602808958,20690514167402745472228194331531391,2535609511667114973284484847746,2535573241236033231802486790275,309522350427382521721100420,307098446706524521676904582,25962752021863400093087530717976711,305895130084535885419649161,207960034568794951560468618,10304702164990592849198520632842384,28272963881132700508156254659849535101338904654838126598885751492868741266,3892234614885201898028365322388,273244834714925284021344405,23041728512206245164304391738005654,309522645611314290210871447,168167626213903181131345639724951935130,37634727000958949562524,304682365954746121257392286,32617194547928806299807,3763488853161210035830299433121,421295371660634724751146931483214265711432442006133328403137206434,15416493386690639870343116580034726,28272653800603994919867749365787788322001836489704918163053139524504688807,20365421138231644363140675460995242,74445774203715787254945616538280204459,15543241082743263616477667363931177124043768802941125165883071510511454318809075062957,3451287890966410616465368284445614758207158239001095048344681311017135,23909772878988867475632,231612340970112304825478283646228880964535747878047182305454554827332109899954,32617663014660034664627,374785156793719442013100213,83086648750881012868731422505558350007,67798741600669224645452894423341996217,3763492480676610709049088317627,3763492480381408725489834432700,421299589358007572158973183832261383792043704707116800258874448062,231606708363172587717221917479531374508506285496830875975615669673521297922239,1383073708244919693518825412260563230988482,10304702164983951444838244588394691,309522350535433719547336901,3723877189608053051911195859143,24339485792427016597706669793253577,309520579431856254428027083,28272963854800810794402768191063550771253176633246997141742247736725379276,280497946802664493416683725,30506011840789780536712614946052302,295010812923025336249751759,2337456890013122232409830594769,19797493857452180447155474391046357,3763491271455481086042254514392,276871169560019785146931426,3451189146832566691142418952235874015108339259381752682773838792923446,2047255705172528101416426092747984448788791,696941491907749485809496385997084092307771,2387036148129485328603557599571,14273789172849463347285732741715561103900973478,231612340188189922308354315504157600575719016898741846433670160767063067367930,696941492232277942986023552320022304397820,2079932114234144445820228672771988099897855]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 9910891649468989878911075773870401652333474804784477137127412343642444911823719426165004866736160069025109691991397681430885623857712655363507063294576833244671373574762489988899638235480881436715405794777138346179726541160910578281160909337310291348677738413046712648926014856802201156793141494039488931931779976608591842245121675601774595999018754140245318525878518862827472042926350225187670537147551765359751116930401788671002960984045018288330502152276337133742609938713329839308437505351737452697965472430189092874103785674284110676106535938605203620725876622297821452096981812707881162906620023775934385417637514193377233617339883778323887055748146225697072353099565290417938210562326672349720503261904377966838196792643662968129105777798685516018480556021645956237392869973986435612327525159639663054309375489486047345138462168997735391765341510635583066764617631913001256535404297821839735380760733500955509381443225793710246946821033175624384101515365046835700099096134774671981781902516286887872093980857182715142380181198017627849263100885714722490214640228533601030221654975503155231834807890907215262259699850198709852952839234669344054089800754930543527945674166501205422233785862919696548660429890449826017085293830552699253400246789766264710387498583447033699352263977932999666033150979417974239854464005075088975005555616471595665036789417234605410326814703719701261702779952201464837393160533846854446617117104133522959045178404453222903995721731594863058952073933742236887695910227613571358779623902295085887794274104306540381761775651573097488787920777410867315128934143645807016704988762328177093791348696878644319769443805987953730886187782836862162025907283505743080804882374091001539306334928374825801283138358773853893167771618198623238190917149065180015818089334457335940813628490732317512687611470949142826657360507844255441201137578050808363104065345850305541381642971348437349479784585896426154343217120132274828061462746088773444797191847767336568840940157992691432558567693168782025897489641178949035274925874287946934870282945292474651446641324589889322526087625802290499983882088513132748400578759996731441963360072610648816715018545719059040309257083755818523247374699362434185734044533867014666681002491329468836763532517036529930902763187974699928061376050958053140765515221976789022528323214775054677900489193292581993186647506292261863175930141961260386238273347161398942002061469788156733537466556114108137371518173556666751801516314071384032070463728520453626038687275681867770438860027604232429734472704903076815422209345639956878904155885963647718290735773036940521879900223597095035640966301708677866352744295235045436440226547782594831045683364761901491722277221050927234151914631506967797886316528188850300672567338793446988413388981222220655312075441435953606879026615655003983653615159651497568676095855869176941570374409742743404753848247857559858473350046655315050581366355738852561603232934216072141391075184609298648918061262487145397661347761368494531058202594960929958616934923954032155615709902965538963272046316197225956936554547523455320626335871325615887927593164037940488834196211677276777477798067899236501493403044013543657968303431925294499284391192853234204)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696981374102783336583550101968689448753719,309520579431865051323341368,229723357652873638582655554,32617194543530491058755,28272963881132699478307276384262095595893631921716268765689024696271411782,25680299837352141429327,3070233959825051595825124317776,305895129976429699126925905,51426725787409643696880622986493617516506702335081659807734390,3451189146832566664204020772952678738262272933918848841057847269563000,2337458098938887726866921724538,3763492480381156539303864474235,2060145022143431281212756728444,305885979526585640750291581,295005647150023188899535487,2387032521352242679496432884353,2416735833167915194939288623750,20528215254729396253992505972136583,4288379048182855850182652729992,309522645521213711166446217,2297896000754165316753297775242,2535609513438380717724418382475,2535609513881012525482542340753,2535609512847994848568916417170,270830670784978366701148819,2476167837747515523384649161364,19554233678300153756698561294375573,25962742157029450015565003040397974,116986019511631773278714811225905175192,23041778062448813709110373809429145,3819512132757789339,479958309151519384916859548,2535592584787124941598610725534,24339961183164980600127596876307106,2476149696628070683185024572068,391706724553847431879596709,28272963859738127861828729851103640322020931716497440822352474373232695975,2228552017806835285576793922217,25962742176372263129407868882131626,25962742176372263129407868882033323,34979170576848733149868,2812866950717478447735753808557,2476144861367676229619079420590,272040631477986096472169138,231612230205141802549790398352483166368672776892298648540791914460084612012725,37488107906035924114106,302267762492004611255802555,285334240503053958726720189,35049241881443712377145271124761278,615300976753017211059428764651775691266752,285334093019179959473773249,305893063778893483495561923,3451291179565853913069779168170980568639857270235197155427466703968964,26714002272539253152454,127329320086616624728549918290070426135774030504076339940779127047601404690942342309255880,13827159004460654736820486876101890863656540874,16950254236503935526301952709224730419492756171,213351479155266679680882796648219744977,25962752094399687139728229582412498,3070166259093691409269766527699,295005647204103770776640212,295010370201167567222086357,28272491986614305977840865359283754463252917890063453454603472644592278231,74445774203715786664649797383481400025,36749301299813494135515,284125314881608709078588124,550804898609266247932789832295062168526313796029455074,257528356446190115056556771,272040779520321841877621478,3723878398533872664338930375400,34805427028982903952681496392342249,67797524626382444011397843746247809771,3367337155682124784364033809133,28272977346295086604477710343506607968675882502203835622527889622340377327,3451289534463104617817115845947140124519337691317919728336813960370929,3070196483124643542324197759731,34978125583382422362903,3763492480381156523909359508276,1897358344025342620608676897223818583384736751297508489748900181706837885782498234,307100807313395375960136635,307104349142302925967629248,33507511276721658901699567054592961,421300192131413668030384279935214072472519115253104688178192620483,3169263123504034417097611058117,256319134469677043489348550,33060384707474399075272,2535609513438380711118757665737,226094366260204621716724683,27894846130026611874765,2060175245436675758910058470350,302259497323733325242538959,2268149173217337386396398394320,308312391481989175639514065,4090301392622498481252409875410,30506011840789780536712614140746707,34481304688683962324103680413309908,276871759855834540557343701,3723878398533872664346716019671,3644784427818549221708359277528,33797822254624552360922,276871759909884328860097499,273244834714931881091111900,25962752021863400093087526690986973,25962752021863400093087526422354910,13382069657230765027853973417681252509699939296,1633553424954927371564205739463043518438369,362693684952237913229597667,227305210955804590183980004,15416473566350498960768513977293799,224886916558638183954062312,276871759855814746395253737,19148456740462739556785849406528492,32616690140372225661934,37192960029470452227056,32174977212080062176241,1897366486981738947886345918629100477748505694367684369900617430994196059078433787,30698553024673011178493,37635663597914204380159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 32577009621310162777987280535795422663317686910753574349040212025300988593147547795044906395622275655743426660083236316994333676635926630736830357934574660048295996745329090259835400092773427339207073053267361726668928259949869636126207035471383496694456398777218198745128838988440829831569457431132178096405023018012586297224942320354086057560124394716964614725432702219309768732478642128680368013202724271489905374643755114669576647868460593338557518346405807168826948723342794191524737007825134725926184589283624949706335256325049422767887095422204616796199338405357891199034116506071996726134473395576235200016486174004599224839719786025892877658395364779316410775641708101727470280636704776224859767886255413475955555836933831740699852597341631588615839911320731791043043538501820579779399808960617473576006978785799635134805581818749934690205335284582753458035178288819608519711188088955259265679064899936197181486493535981311814400893042556546349124854803647419131813842375429265240037944721650402811682415456928303525258455393642503938202826601358208473868487922429877401833482418978540618687892264897345775998764807387499906265439699591206699939954146607802132508165960582645111968073307088895612918410904097472354675113107176078040784398605434329910228613255160616813844763017504070629003599561055545381688673246886265487636668172605159552956823105591235048359410339470535429401376766510183078998542099634943519642143994722865011263690909117768055051863181975158497167719173511365279681328038084277647523766954621958343044657590846239137948835406665246598829534761279733778893279986232224578156408157174586412500078838135735861073176187225675824516278062109176158403366063761001320059954512900531009398483483429539237886814705974270089040177141525197979472459470071880447789303265287114742496646368979600428209779472222881754537179461026798581571511268025977378565690089222427908782619853121311058521155261025498767991264174039121277218556180176717652307682459100349986363018141699717215390694980296741733885339738801574115038295007371729914456423564799554433865587217429799817174837948047597103704994458729371299660813870914620057573553790270116180891492162141826855232988855137743835920740037578917298149789220803333104302054456084329080286102743572098938191194379249209561522869835774965512930659746373380383716868664229437603201524105972900983215967081820930525824699021809773944789986883916503623783739700487694206821287816284504826869083884142194163390014027012474988216993243413259906955208567342287972994035933362010653602217810181458649229383720025294424254715354302413477637584972803464169960927178544557045471497271608980062579012498455473661798639956710479816053317645216091319869438728908392741927913808241230918338826894295562571548030801117150894696014567760911750254441635832258002298742588433661302648393705555666034069107562046985271291838810093914487766018289277193817615014416138536534308823738972411216886297988725575848751483466329329214380549810493493235243114350509195815788428843054071685360927552781959833776882688916379435524773869426331161743535582066172270982931815144775768685146823804614460150910773030002875863033947186036636707330532915826740372179134440873976752398846762277488971751229105405489767668136924641818489047732128687404047943991720350833731522010793)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [304682366134969280585014273,270824768637645866464058370,37488323869908681137155,307104349916928658944433157,26861720371111921392646,421299589358007572158973183832261383623683859364305082872593554439,3927605124642085896,421295974385000965141771368387666655987792967864566844111419513866,51652612997558112590859,37635645810052944600076,3451269787604481784744998634998735066813769531314204588587106882722829,35421856282648058960910,51426725787409643295467208083389747936274818508488868233124881,37783526058003408854034,37340443892473248226323,3451289533659439436258389874402289209929023591252264721598052207336468,31436639006588096060439,37783489989615380241432,37340461887071689808921,3451189146832566664204020683711582995974645797578395534914392505097245,28272869506508619188043886951204710053924420938953028199816232591371967518,442483380261466868974722079,305895129976440694243204128,308303831273890294772243489,302264220284781502705277986,295004614078322860752018467,264782501767774642820324388,421299991828116496522168721344095881593094642096628267784506088489,291385954105702490733386796,2535609513881102575493447621677,272040041236183747312163886,309522645611327484350405679,309522645521233511772429360,459410555597559907776633905,308311652477198167364377652,291384329711228145885453367,264782796915679820830972984,454574999820965605759786041,411053227052551430178741308,2268178192159897108293098445885,2337507670653596717376547757118,3367343204443599790203704843327,1881896165367509749794790808640,2525696320241621097392370752577,2971186667866548685143282326594,2812711000024906160495431031875,3783298311641415384663353433157,3723878398533908750318340185158,2812711000024906160493820419143,10304553583165017636569135665093704,10142403270453049909069244167625801,10304702164991478743359784409111626,20608176124192823071773857920719947,10304672454430092956103678298135628,15091123008167146522075523541245005,9087618921352024811390322480585806,84415876746671973370733302711711669327,85080896432395979681468193672747457616,85080409565416877166995646704291880017,166172810535768285987940306368754326610,84416120135610193864954839932163857491,1897368296895916639442841637054396310231091518552718588881493591617429766283369556,85075865711395200756815505926088334421,696981371668389068341547059906725385378909,128617809089700860333219428829049656055407378111586,305892915610443749014707299,23041728506159402204740819974921316,421300191665505091687710902885019190272349390863570080677726428306,3179183572322485750752964517011,691534197289090749127813928426111381806229,8118456822332903153371197981636610525114178726,37339633152170874707113,696982703574217560389443564147258583030956,103777500037840659411105619066793958897398590086370,20770990093669941934125653364579560,211586961295173613380836585,276871612173775768615230747,19797493857452180447151076344536355,421294165647839120474177620527173398245019976431828989283434143020,2416744297419774144188359548220,226095842306254599969643837,28272640323919862065412185060028855080276327865520506137331164970342063424,3451289533659439436258389874402289210091599848432414094482551209893186,1897358344798378649723716210054997198104373938738172891957754083669757974077676867,2268132247813176961412035648836,421299990798273506749674109581556464259410660397642318163286596935,51427510455058486385937229589987492500080548258975084142566729,2139417916241367092773257387388,2228535090779325331316591238526,421287737650459803722473917928118979766899265661713987282377022857,2228535088418015971499210841550,127329016418607755172724193532547522003174284061606464968151361419062977056940027852791295]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 275629908860081552786440290938331179953636276774712652400873462560571151861278936087387699809867137371781350676997710566077231036295116793459981624431407156349462925967186338425717143385646483363928335923668710258455003195936438689188850821126816771565504005209643819500937770951555862547238020108219674962078960931950850923347925417679845667679125895210869857802567319636634224665353450900434369845437303558651332101798066471634242963455446690112996962454432970617092600209917486104515643305907602644215339635679401117837814151505582898597579975027421820354823585453137447141828189771047847186804413487885167866920342742052853618847263406666043899800405035389906105915554724727391696278137781926231036669247457328576107594902883456243290474095765836798114642944436193362387955554698743090461268071087312252745633838140528168036387479716311630228223070222679049380317132747095685705814502142385095735379303291359845127046161843554586240566583756072193838333214826984886331711253793095871756554388007183874106167072812685210668488879749291879630747652018246904794352358086539369917020543742242405529757984652325389296459244438433114286249837474454787757956263687190800026256751155923442789675151654418732358099872165152002024904532190486352333250707987176002442132137967477186551103781148591341682268212883550885363873239058252830814594801575275659890847036138846567761598381693005243586107257931158948117157405017263094605011924187456955777582517079796934568267660332184947148249367247282413387416278057808520537901135397715675767492578403494722483273058103125839821082762247914114834242995463126489194534949314680411433186848654435875021279817876387182974369805593887904088783143817703031275452468130414002894574695488327212042060734873360101551692856143907455305350722782490617216967350398473562935047385164465631852099744393722220284405308779984178736372539497214918200020215391514321141330315720738123666988819981376442070700753970902749378817708704602477893445068130194599681544678652518929176063105033330591437428111973990220496080252213946245767028098582636686912432335905579374646631367867882835455620534173890030012072525669036834428910908512390464771137048817231458761116928328446416545676547572286550777937755149289015554419263366119417263932871568934567345167464491893905463031415341291665411053143514380757336062932597495819678063240342507618961555125355375538864390151035108688581725650625111422849941783275383372895104438236339692117043160677307922169642208817626633619135202246315073522224417008085985988672536447692051663710762496363859992366040391314560834432413498149606199132419895862410515505696781815685497275844217088976078321705449028541553505187037960021016900247621649361778645704370769382612795270462210474530423381056072895671171771316173711000874722320962296664365176144905768655899229129547633224399788788888175346275731708544079689088808232649758655411795170546306852796268737731443645134741745936644018065339573232589016669240416414135469900723542857626977305057856040384998158293099208134781715905413758156214973436832546502640480296954129993668737311337805263380262604403258538471775295952306320265346131372125264850729779074060402818717908868670)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51426725787409644009091054434584836397326570515345944639086234,2535607094701207700931704888988,2535607095586705494857716997789,6277676487720903689922108748190177672065252356271417237152,28272141499080110232956420977803878642314818512553513500657801072732970658,2535609513881102575485661978275,2228539926335264039821157899943,691534862065506381993547226121776928300722,281713808976379604833345204,15416364608281867225941056737025717,127326405942459724997663975302050514603785771838174971233797606365848956311284510620556984,231610021551904935678160232782253314368710706785933288078840986908075785887418,231609027565631265304690665335396665695302785175868605679308043224859104157408,15543018728455696868814273315076055947793967714462432027335883032701828065892083080940,1043057917480622656487152097437891108850212460836192685064115093434224227938329088251120230126,37488107697126567354096,37488324114002409987829,10303978863749071702000592935499414811181522682,231607812750434443496861517639696844650634327664196385009723126477574900719356,573444107218934564500492873787456846177702102804508248220127075078638657686536018438184346960629097996041,1043086764231934049078766846006241950571218066232980834938380632656798432728486757793809735438,224885586339236509943504656,1897338438173685787888406418507794710448236260537636146806524078936090302296792867,9367540693361445987371271806307526928780648697859086753592,4697622767450163918638441123121769110312619270034956890829205551678007018482283607778970445830720603697356694,1419773425866699381726728709482563910663618657922117712756416723257381454658996911877879157945630933793657674780048356689874823061474,38482925726629956584143041264312865299944778970226613807718190076678867248175136208383652340481510707483810635767,6130718567381125897327447540429956962526052696697101000703]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 19146184173971616662726258596628664144157926993734069259763114117394388111861704829749820090285783942771517955067267091821040031686569008258483891976966996800309791823014935517611639306230057185326174963220863326315428519642575051263614375510715932261725885919555464775440255835084203009051650171216996029863628399943333913182043228312967225842581397846945298570597639034118581141950316329369822015756995959073551863512874293383039612701927951571531580865454579101479388738963262063859589323294808968680388339077410147257238744053740635441058641705346993694199307259566030246650101777233664471876625288826565316520782746586853931876508859272004806427991531291964973076505359537655780755804133777152113664819142814372408177668632979512900382781503779077590347433291980370924218789279090707088484186422447944672138005270659615996737300563378930767144042948877906615098674317092018548862730237344493511964574608081002786265962745129582139129617543954190947396391375702420027446551621336726725742867431422022621346905306325313956422237384916024950924779629397241959802840197523799660199320048344745856638939893637922532922065510214145173457696704683967304311292690580328779478464535987605920571450396786396577926888288144616880068753413699323891754033703376384141903594556079528828838047496934271145757583916987502828913491604734494111461293273668365271168509465158832848889421352145582525037497589838451358330565552898176886575058215008949161761729805763338055142118289210152780309417902618652213600439635722012234515799038356391662126363413683557968744347389436800822763730842360865526793711022447214442948138181190583147483584815067147359085072918142443299524100062696809585884047807338014859846964377120324308928992563753008638001425822031706262576494348988103319140927049908070695758542338692817506273100348633364937464460703458446129022527659285336919165660060539337987140343736875154458619678865362411057605253731014178695657576485609721105559979255264764640778758980587742935744573597916504807631206095324819397761631257448985224597156605053655978821473482013871254674313691097945888734558684606363768915521794872092718286807043592411805962717248270095594631920348577069139421149513749524617770529618782675131114031594537663777059774618341547406825257744259674688790870672286661686090668864820280061837969486062728461565801762965238440365002990380602223064286204177330096193673271574059540541194279203296673502716182081640275337077696549282316795494463955615262161846587744212058091647139614675857743115384923255392268592029980990467080331442119805128452465883386377708210929941449946200672861408558070985440767386292831453429871417393543000235177003081402114859888973217027429717985547586494721341137711092486721296999130657203459469479228645239583866258185070188242161658887232815351495053093303915273655349811735955974500631783678277498201935127958784747209959816039777472922218462280670690511164148848)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [284121477454383237738668170,461847149182795861154799756,2416730997464690779602815688845,295005056854228226041061580,2139382856949714265776266059982,696982698705854903083654755735878830334159,2228535090779487476296339366096,28272505466587639553187703283490700568878174594476411724420379662974099671,2047298245255517294055790867933772645671130,309522350535468904187863262,10304702164991035156725125017772274,127329077423473670273250685322663817182496079366222983375418242889318099403063798453149995,421294366515094652848229688550366872175118307835375287493806956893,19797890041790804217986280237179232,290169648056909019190174050,224885882910287967639085412,34536502762275232358757,35420883443539787686250,231610242623510393047752720234247169130886178159575304927728855643038130545005,231605383093062749449555487258820087833220348087049699215605729250327674134894,231611125993116308695633617949249739421142213424734616448173728458597766963569,1822466577016127052733388956018,231608143926406137131899606524993919256226663544340761743551577861488718553461,2525695107773648283055474549110,3451223704436967541659095756550887742972114024205205902608288491413880,3783299521305050719057461846394,37783489987422799667581,31803828511904716340441233947304318,3763488851832612035582506213760,309522645611292308568744321,2387025266911683102404143882626,276871169560024181851693443,305885389230764286928855429,295005647258153567937765766,309522645737434879845343623,3451289533659169639217504494628925755182375803062919763160821673140617,670544266209352282795980644680839685217867098177413517,32322569069099636367758,37487819466750415643024,210377887631196877067919762,290169058301530614695240084,3179184780067605682460779094421,51428246052918102012600132628253358955473096320992653408641431,307100807313386580942823832,290167877601823504884572569,290175846847588086878773658,290175847388020042164216220,307094019776269566512963998,2307781386147956292213910675872,291385954105731089848115619,309522645665377289028510116,15543100235230569753809830414437593595361782168663534140720032551720099773472937255335,2535609513438380717723344642472,2535607095586705494853691023785,85080734143406172115689785660422922668,2693923155406400904821354144173,252572792570564107244555602068406968750,423142632894712304760725935,25962752060549764262578407898849712,3793203037191682791815397777841,231605383093062745833724124500356691365715359998332450053421755385908349018547,275666523384999464892768693,111000923440223753814856438806688113078,74445774203719413442108641271005520311,2265003850345902018163299351577976704967111,276871759909884336914473419,421287737773062441244071952952518151567847492795606690501021245907,2822658041669001642297349120469,2416716485631804297076852040150,2030447760270347919835995939290,85075865751010491087161078162454323676,85080409535702689889409533987412517355,1383031836670477852190959284126598950134258,9479485561151525555743468354996324826784015571643850906249040548721341083182627272971349576229375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 48838700044982760647028523114456721368821990841005671493354568153480610833596604295352675958639274067567982261592116361623502135393934698626250466384500832462323272924811189853280838961331281547632976970235057756819659236333105738597873414230517901676137969905219606078261137328367480421572329618760114513758004521760280443011176223698287614701469718105969319575145645935883452808019640627881069110456602075418043230311359492888020773011183453803053819722478676256165679274128332410040874549593136867004665506546687437826250285063955295883471387854725540790758453972164193410488000079683509784854926033854011392139379798311932263282925992390479245785667710388689410948969034993709738369145809639099617996144213016548107183288112743683025742491571892960219679761067215955425067393296040591719658319702780219419902188305848990785470938557146090077469840773456674574999182913363193095771097040937092045818008648545808350289522020727496033989895679770327280620812326525987973299293526540197137151591943183571970781327968547541185881065184049568905906219638220918557942921560250054106247391712787491159890986603550112983005715894832541140557413975982364998184384129825471481319367835125087591120315470034773642061613263426515274617163669606517296111365572341706291756975947433450877297546127425613455475611624326646528214438394582581654047488075855220328060733061764520537422465870366241296180274593446877908194940501283165349246671197872157013926697331886395048564968214467044894583121736393368410518302027665497555730961587121231466146738835197422298058187305866825449317941515032153778211180540254420307661710545280828434181867738013529892591522947551880173014464326650827497233391078184112128796121319773246868892428823835231802747930079334136021771823219420235824261260670390047703339162804540451211616861238424776961606032559614644627758590287304464919349141163135814793250913522189602675661382550293454344243409820052075757387918016584133055614141732533270606019843394257971467098596527426987848337244312189493644762422057831305776420488713165017811526364095315577229041500369944819583475891529232543900163813794727415053797991394013632584739152125182500051537257743313791806377178837638784005831166294138899728056998612764965343035032792355643294498291917677989896090766662370580062483223661169456176619590421594299983383890294732861000318067709816739029550008793063101103500017082725130550775011758272481562018075656174380369683922446521166600517155474641933367442085429790916423241663020714274598194572610315979664727992463548898781990926981537717784523427037085176432168978491150671747545614358387845171011751429703497816261177335994774483773219922516018568068161370554277464488531083856761636866908063583100662012011439181588773914131619189342943777621163324471269602061089014369853622578197700793327963748075991393498690915714240002181123971475576863378310429484963133314259855305155350769806969864015637372354064879583389656926810530825849772395275042584040557058477945192457339614298588717286352406901489301167574366313016454862110350979191263538763537994392799863695961263707992224215343252775202071801930640040673071488905)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [231612120114239074126342265958307658295667492290411884098398126058836818043441,227305210955813391914639976,309522645521213707139392110,309522350535468914121024112,3763488853161210035821708485233,4278471909355921905637561999999,309522350535468915193946755,309520579431803452097077901,231612340848771146835542904132606491935325435073457594960105924640471052624602,139590177919436654624849254991234444822585609560992,276871169560024183193871265,162184639830051325739460424228714718114,28272963866321753029157813009999059014342674899030906487880576619462435748,421299992244991203328984993164729564187998354768915992418418860966,473913089847716669783810983,3451263203979314455661839739580042745233133476766866632100215260095400,28558900518836120726630940724339626,3451189146832566697132018082039638297195120165348612787154038469600172,4090275999424091667344141689774,253902021709162212166837167,291385953727318742602654641,1897366484441613166752482411722008451272033755987154810154659522541285733282259892,682521274089962391061284904197256540263048869684716469,275668145617477685215929270,224881454268557395223290807,28272977319957973778089098042480213839024385818913390656776147393569530809,3723878398533872686337485448123,2535609513881102575481635447740,1916655063575693999298098441904903649043390,4558194811560862656,45749042318667342390210,34683914569881133917123,5513730381169956297805088666229398944309942757029069193863008100754374,1897367391607624860382302699178714360611715833855242970498199520538009549379904455,19797969284462789789188843414660040,191031531319292801675961289,270822702007711306288636874,305892768721132859352687564,1383073712788734093864703583530619246289869,28042221911050895467471,1897311298298370013869867856192578303297978223450899419589348093601718956925789136,5298050807832751179447752545533228606072960457203441590342864309724113,5244130914498449899858418515359189344725686168358360445380657089225682,5459810487835655018215754636055346390114783323738685025229485971219411,5500250407836380977907755158685903087895518981388123274347566588666836,5338490727833477139139753068163785303853696114852879839460944927171541,5405890594501353738626420605881334380537788975909231270663703952794582,5244130914498449899858418515359216596495966109373987835777082291299287,5298050807832751179447752545533255857843240398219068980739289511797720,43732916042411844723832857134397745550034818330206091096562601264247907289,15542774155660247153621958281864583061058097797829499313118325559336617112095525381083,5298050807832751179447752545555043899834371616606044526162745106539484,1897311298298370013869867856204552386212652089131225149485454256356635645415924701,231605383093062745833724103542787962947357607010448849406543305846536438457310,1434200653745361373477668235725738269159303368234370678640086760530686125981411579414190433247,1897311298298370013869867856204556771252836420424864530670931594112054679316931552,1897311298298370013869867856192577938145609014470566422718481710368686526810956769,1531978380609416705618553628771034729112312535224381209376337410251617394206731765822590755813,15542774155660247153621958281864571085878343190443544253851503927849289901508080640998,1043057916994918356438803146201118606289835180635432545692599600544798895476306895529360696317,2416686261453242189234942682110,2416720116099134412850043921407]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 331023990710643895909563119129181040082664257800276531144153728028618769531297948607927149423919873118788959295177655563290671864424103314942790011554313193052029520996445599654488331358740775205830273408085132585005360124654500993815487074448402365790646862734333326105485484428635137401945627786153223115206183015255997971793260418962150276383321098255305989275203815309000517678177498462646634160628331992594274078192352350656439070214023278125149386088494268186027569603440645594289134577892242394117815811511776438008856465090748142205445389073706064729008869369417518300304647386106661490284603635981970258813528998273571719001751910918036904172110384230957344287450419818957433937957903890640605006323198918457359085807471935172662500712405917582922788602207972413436020335655115964681509196623320137349937606161535398752143270534041012330184026189128096261560086990632401247066338797606328070261820129725596206763205568306013798643138722069827889127082888607176313908459734206181962448211679331720142497447088751342748942628239703841448054458906303843427172896943681217350629547476459794967313808428043027743311594447909582851738771826455764527807535650320889309892162749187574827061203443577592273438828193820637394186314181636566623604550574555374718652686871140439762760951062758409729060875190985053010150149378867834931162342834855508810449321989641260331483912631167292066424094778818682429468074796137690427696437329469657157957316287956220962331452285675171939963856106798349405476163643644905919285424885242908053461312447800341816605092579917608684446709235036746261042848796713980634084606364432852913408304754563991402500257656127395322458981170532766563041303822734405700597534788180717566937443673576344310662280609618600423825153416918535345686682221129835335277048138742491546912622297847414083238463328258135437801915017122662648741922133744844407265337315163107767897719408378776419591357160342763908318703268842113027198466919764629092660956693354266287961416772689477045403070234082246811443623979194049871391791828156945042308195643416229263462727963169002128770103273122830749295541928353651529601437992733165151282145053115649739324289622296080918818035871553757689193726281516378040394869277819393626688892339618874611183027553582734582849257583531440441178993788801004904739497192789716227186469369584033847152591243077340590152306331299349229897842933643350053266097656968872465708893105345469486452800447868010753379549719201317763286232153057608315288398649295077775614393403272739796182031296458444361868439280258288093368789722270607051722494915768002284143698628783146778371470012168212631360915761758426489495760957961613798080915135083479266629871049809462479906799340173805839559297057364048603611379399444560877537360095506783894845117517178245574148219414649628788087852356322502642138078343619297945111612724882770287996773920001853035496144923017435958463916567757649745886950542828218510530090769844759509756988740818373157720977869324553446993938724583059992993435915339707661541029651383062698821810674205088)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [295009779797226828402893824,15542774155660247153621958683599088132551935221800651107963134341215439082516547576838,56377825827973983314951,231610021201409172954801952320753259497817284451501732565311750667426054284296,295005647258153567938290697,218841106670827722264290315,227304768017763045266859022,15543100235230569780771423590481829262957911763519814000540041462442475078597152252948,1916702915783829464412121803398435084117016,25962752096824622490822376517248027,30992779768966474542991192768947228,844453766232927922644829094938964675837057730368052769219729305801976581069747391196468727586519592936488,302259202175828145889715241,1897355631142237394683934002934824107230773802095864909475189304001867498390463530,2416686261453242200233012405291,2060145021257987565674698253362,2436557382677474330519436305459,3653494061136562151973064625225058386751374588444094059391969286595636,127326405883168744682471087182753736119364646073661199425366162175878771402428819305604149,2416686261453242209030447604790,1328587322982882755148254603392077159801912,33059159596418252842042,85080896283817785163665322033730823227,154209109150353388801793822260113712188,15542774155660247153621958683648157925797859563671652542357300051050120507831892517949,2386991416988733892787251749951,411052931922660649335399488,28272694247099986925656076015189220866779365713074478500548980434583594063,4040782583748739252703300101201,28558900518836120564490359022724179,2047364697973504235706489508288067883639894,25962128096456822802567497016452184,18255842529252478087832706872779868,84415876746691316183847136778507494493,2535609509748563508813944890463,302264220284781517737895008,3070215825937757376390993781858,1385311790313333707407225539194039161344129044041217927427112954374097887879535351145108284517,309522350427382523064329319,20771693310112031555097006074766440,85080734143412214383964900943617303658,231610242556102297250151452499080327759754037380294538159726432609999912871019,10347230263158903129957325192310574798554739264643701468885661785814221477997415865111685928002669,1897368290821665331751096027056661515322012136453099815335669801475952366932894832,25962752079892577376412467714368628,31436620943808122168438,212794558696989164661417079,1897311298298370013869867954329172736945563124349203501671066880032843242257196152,1897311298298370013869867954329172736945563126343045495348440689388553832677713017,3451268133060015214223329933142343775168943465191989950768488964334717,30587141479201287606885084151325823,257528946742000473761555584,85080734143412216745436372754591622275,15542774155660247153621958281864562106412417255630594875921105851079797965597421282436,3451251684643919728021311879868896567320848351631022371089933770073221,2416677798529620899475105621252,1842266365418085122454698403077,3451292825271327406942479533886735852378264349313775387262663986685318,231608033498464588482879001582589237910479483038258686153318565163114739705223,162180582872692704464125499089056638345,231605383120024343027677554902339054379738663896221584985976132578756352976267,28272141494143596560995795276164435349089192221573289582676111982127392141,31436566948994058134929,1792741509553738363145053382038,144901268014102835470890397018098181527,1897368290821651843550038724300445839796743661523379730489318406048530981412840856,2297839180797813474023931684249,494463942923017494827967898,17526131376889907790096122354640283,696981374102753636903678039636835883820444,3179184781838457049551477843357,304676020545159097721562526,229721881895335532666103200,696981372966730681650517068007222308414881,85080734004733911041514707424098821539,1822452069758609631605758141860,231610242556103946169452117755477041306616163475523459382610868402714873603493,3763492480381246578311063053735,2912746414534041720601207107331039717010119856225012322368893748315331016677828012,17282643431280419404746526927562158,231605383160464263028379006637576340383135232622626368911094225779462400550319,28272141499080110232956421708822322584366871314840103285070235892171318705,1897311298298370013869867856204554579223409659444350678651275320499673059816285619,15542774155660247153621957478027729071930291468636733258664851194437203150183206167988,28272316746960969498715126924957777999089125966758743204363078902551061941,15543085440982360111940427273059766815275445544541903040238708077457694844377992439223,307093872184388356607845816,421287737650459795684080966578167879276969148008190205514119816633,1742397262310660132268955600430562573985210,3451291170123817711107920102710899578481750547249970776745313607525820,1897354726295091173565612209449482871197287755729515438153857917619695141736326650,1897354726295091173565612209449481044097217304565511025693380830486654240666068477,1897354726295091173565612209449481044097217304565916753171645407796783338327287295]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 407164527490482695714359696253154472966896799931374067174896619463407475929944228250150112856081848248716375662946275786574907490138397245813006701276310205857838667563118416284748141452090035048509989422893082584856477919721285611401994928771555748614294949651525674169419684702430406841828933137193294187104440262470706676942834037455441710177225148292819799559102202332441872301795903586941610584980376944740817092911136006051414023568710008824121904684886987661538968553440064664075122224463022247581113994898658037291802463546638378393456377178027124545289547025317928979223489917305733473811891290267444922407628741695454896826946446109950639405429753637114587487775857188597728022283395259182218717090441053237744140872433775540845698545280642423246248612771958641619124141129960240178768831866349396958173989945407903115536740002261301688852090192716845648986106919168410571192725357262292261187968354830170132527324252942432119089114404989078403410447889639344801849831991171852433421997594506106660933161392197322619874137330162749124627624232645301117597256113565238066336917924639021743164476945003500088251829197406079784167183485548284576385201496367314430821530967602574316191531459410423698330100896161112313923554207391116956651596765341993641544843713852438893186794634228999102507443873142401423983953806422651423314178619595014234430810028054223109481091615352361324768012738241631727112270198968361222700763216892237582749488996387124889627019263682097497938315423619275320388989638370960824132145759942076559129822906745381294259734327285047369650525190270373848413543301055310919928042705140598758727853627657372483824839094011084929598678620541024049116396171013702287898638207223858535447495444575664770809816524085343871827263888545204609215709635375147681208058320810870513294666107171293117559501550773381854786864249633266489643418741534504647503856578954090413944277441892000539445336996961187351092439179225478665554065444227937379202997666545781875650725008386104466086674505795646244441392566011951952229586582485235475862547558518395646849483049303559404439706467243417613921181457804352065238306058127054775317298019338573582045619877954603489154215881606523842817438692248238027015796446604993020296055340564695829643841439979889418005653409770367652563494408005603070463787382467852875464027691557030560003182812319918979678857188555154719636382800465964925023690729462285006390397703352677849586200762724401707938376685200741679630017694917102042926268604698301097161617139054277270793252935958770963648339636669772621292225049729483685941138233256021857556531864304122652358482161829865873592889293086907175251839481959554040273853365394723619632121284322947669685302057426231473843742874613729968010636191636011173396330401817062115461652969759720510793828307941739688587556458556888210064167069708870169860345192760751491242375226291317909083588065824086922995192849701899689590152401591813223051595878601171985610496772456873325715979889175682574854859966779863365337668367638826240490732118774833978269368286278993352469965841267472314860970224604931672975029325087452253617657121220393200830039876118392182366536255847948852667422993428417801287978730756)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [421287737650459802626481510751966551003228963099586245297764738592,28558900523671824005078462306887209,275661800676214423111214634,25962752079892577412450068075095614,10304672454430092307594128318244415,127326405883168744682471082245034566332522231706037008485973020801643247772312487510287982,421297380602834431143757717405683503214845964447743261265223394935,5709671416650406791040807536913847425306732154,231609579934498554015370565170080340020889294880874877101963137480573328467580,231609579772738874012466726400981989449966595012461674107821517571725387015806,270826833519922070271469185,307094610071945784262993538,287131422228317885723299396899282101892,3783299521305122723869572933254,139218781199998666204364634943507388860629688002191,12750704599033541471000904362328285219165763970328017195636994913488056147434824159006086516352663,1043057916994918356438803105751323770193993054587975440159536805989301353298136010529590945442,257528356446190115055904422,1897351102933419159400614064262401561933811299885685319898806900315433857169925803,265995560126486714467395247,127326405883168744682471087182753834211060652404003270851007975339429236002442169721726643,1897311298298370013869868027906922015712568924147933020186171422388769779027453631,307100217017585012958996160,295009337021345646195943105,1897368297227267850786398435516739185731676050293863343893594491126315798565398218,18256347675284002096995674394076885,309522645521220304209160051,3451261551041884012109124960299435119743037148040842481524308991453054,20771683412635460674158075918198656,2476109802076023415819180615554,145565638573572119865214826776521615245,28272141490852385966030776916547447676474787852566183587730575045476394931,421300191665505091688112414301910853415880708656930086717473335220,28272977338058523908622364872184721380989473111250290037277408686548887550,1897351102933446127575004991372382645054504028281355437885172469954722339841026047]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 64445314065845551348905210473860837367456080101064580026414533067075599708356972722628335093973637808835912095276394110844713098786088070442620426433189493199012853516433953327524534708326867757732173678526514271587110572401876901317850237096704945275609882633037509688647859214317068332911978678488408100606232794644748533080980917737246768026894182714491229610230437968883218414982276135430485564316342257609946124637206125096352521157242500036615562315261466595068103544282882203106608603928280380222513863244999771937164319120784866312847309615433641363416049340153296112353625894008566592809492522348977890449959220032238609184790142294504527056328222639950461581175108021665936256862508347860223746529670222962504295416131539510837384535864948204653053760110007520546378319517778599920954647252004349563084686500847283917547768942740236777160596494560171880975915074582737093406089979306110693202358421351087693094381754565106247552347263892641928201809606472103987229498338020900870808755891463733325211528875179853882787624356883101206044018396940665087037008668318293859342802134197392572685122432859567110888397939710973233403714061482084247335537155742874402955394001929234019419416066226259576587991673275321964280626592206605136211517635787737822625605246919102240572723159872414815649953167732033072978644897753666627321714428296254958970994480244517242232166328323542674092829016514709296130087022686680513202178589690712283569028449734060307911262884756440597294582410310264613577356858785912257392988157188749918000554305164116626346155111849985932129771272232581155906971808418317652892651450209036483949595830087332034810850286601394061833507415942864600907834471348815908372757318656972723759527464303958832739819240640932874937646401611160333306130233611861428753473066648556412606422445809186624083848432877182639874194792964554456578810000605712248901271043992843892003239882397375994996967837638134787923698161505527986256890316088050904309923457910536093926083867415501637833670224022841815042938685616048250045381649553096955214961263409686442825000126856148778701591790948425810019699008724863182559255882625021448288652293473396090321926486464648783607845154335460142008266988865166660058656483288607883501207171308239633338868138889778114073973710052275050410522105815966281579618384116653840978437665125583083502386904257866706193779043107907682110883208251009300562873906472762264135797217044626791348319321672881009556000379100316263024165810984714795266729378061588395394696541386049488550411118854045033253627303004312031277433015433717147277355759314437365470070311812561387459636808743124798901379468134368676196441424682409525695637073039237400991452119710040583995366496778597082721289290843647232595080883852933480033660022790617283403549155265592411647446966093589611047612823138032129391965605455419341038214901468085484166259628409524092625592659029583610898810320645180621734317760668311721490066815179070708835319374334936080717455091582710298570034340589601169374)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [421296576054905508959769355767449718583060226705740301404071700547,20771693272635331147043501658875972,20771693316156660653170151948298309,20771693301649550817794601851824198,20771693308903105735482376900061255,51428221709593652750098459685303693214678175102708607089551433,37339525052583531096138,27747164064665387051083,34831578539479455082572,276877220524476501689411661,272037974534283957713119310,308307963849053923833489487,247857392611126455057885265,295004613916182279050864722,459410260233429169751369811,1257880076069948437562737535060,1257898213499882300444222695509,28272842528456580651322463128570524831682399089781014171010339124154378326,10304702164991035156720725897488471,3169280050826692272139925956696,28272653780851913331599942187619871759029125367716413652692490951146252377,10304672454427731124352693495113818,83086567492464192441262722798060349531,85080733846238899648816541357413541980,10142413171556249846133802480871517,8276074915343749669611879468181598,10142413177600879592720896649570399,10142413177598518121249085675251808,231612340188189922308354321492660737961400829634339846393324201884534489131105,85080895838114635157125884663571359842,28272141490852385966030776551082813581562573429312095296231213107283667043,249922448483093774197918239283424667748,169105443153483118579983586327397015280518154576973479508638882763520838120854836763371621,680645826567266807663659115866879775746150,83315585216059862108909127670110559182606841161831,103082735135855459307230114128291586405890835858743071887514648393704305045179165387439127214973724777,1556482494999211605346790083292026803302837626533583653596540364585719100326276838814682884202,33797804233626825140332,28272963828466108448658291827741956499271121560113243471051409905515669614,421287737650459802992302956768730814772664733549375076184124991600,1897311298298370013869868003369024197576874480075034004455103008193208863217100914,3451189146832566646243991278208351267280637094421895548051720221141108,127326405883168744682471075659199295165374772072528019828117570397461497034666708333373557,309522645611285702908029046,166173459780906357072363864557716842615,295005499630151183516182648,307093872292432967836313721,28272626839005796262450560963619883246517707461394172078581336998763473021,421287737650459795684080966578167879306718395315136763193671460990,309522645665370678268045441,309519988901836724865345667,2268149173217337386396398954632,270825063713431874027038859,5149968548853448087524768800466336656951495453456585930833270789056663,303466651949645713753876633,2169089789344289188200529373338,2525669720921750189604904675490,2476177510334555939558418131107,2060145019782139935793348880555,231610352984052072618440613459707227764710350139289251109783884380401942046920,87700089964721022506626378933575159322106039019736,231605383093062745833724115518697620689166559622405476337813986210171511318764,85080734004733911041550745019358292208,231610021363185309811721913883954568433852707363982302819907228258599311419659,2476107384224384177762053466383,421300191665505091687889325182157486198915901662476312687951128972,28272990745628652625531533385200741932688227073183351582271035889958168976,10385831787687245000189298854504849,421287737748542512590128544573540527582316672961875540313851734521,10705648194920800120436903054560020643833620991]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 473076937567177084217414163286801131512084571130815470271452035190307805365134803604267102606506800481215851681542416435618210099194780229246702208372198210651026821705476662388306086345207882826287824576112913418008831455987230893644877183252143359281981311524682871737472815367007813153452745725125493626832898575217146964151713432580777824655136488401128056483464979090179780191818087122168723471951507702289861829798446423283994870380825195850428900807682894303348945918484984815746988860352895409335341070226513514204006763010248823772849714344638061336195498002829216793714236690992468902199656533376211758788141058632531691501264848893520366606169333565294956024583975373981476993529383700647201994169645495885984467526262563831061451988466418868054178639977038936681896260623115621291476138589083883549874848403942199460905515222669484119607252722628093793251382975671565027322937519902097333875964591815931959003351205140308418187530932492894181733013819414337015339075321002129416563924596601521964105595458410362034145824235133039650789384381720475078166766886734456204833413628679921784722736384163103336662387946134428247812652259607091510633953261361148045357319611882991961763333225111239121563785715148854026333223480805307257204418082141751597730748945448016865415533330524177575504126502627942738132554286620874939284209217146327187589112245379247794838449827590167946290124532712277132799962083741869310125038672528969105334381915130325372651043140850855614684011812985844571470521530877166529584988949987002403043954765104280551978897922907456019044883454674861609267248213834521741231506340754398152408237419424149662596388442101347345592797259119260432068516242475852446464707476684348616346021740191942971425769991046181726895676827894865372129628187741743284444370043357486017935196603117256164616128337197622900448514431779449777836931838991263772203791650201692592895599768382664960464304885874256142417175671990608464787072158669255397920350778405104101024176477465482877125231208495452655575452119049682524951763263967451833895644953675096391196449478711562505794116101003915268895278043332183753848722516787686970179696215275457821471416018027441885183774105441212458449635844276873456654291157703741071004681903439899594518644168356342642798030573768218713939952136958319424059372251975155138003952031531734078002776519737638329177343068002700331770188374931772613201129869854125288333339795932146923700740553031336618712028590932420492059232416000567852817130148090850101038842364613565689684960053674633482044457670830527475777370408996076544462154900432148901300677357147739184350605224352181290197151725610645413998712851847721090617826716214848629780654821730283011451016178494134107794195940892600266922857407687085107493738900486621140548988389572618868132198849885815341877239219077348724754571116231698138792755960892484779157524994913639727198261870660414417841971945422710898711112121830118476297510579493770223245558207026953987950366708106292011875161143912352132261362586984058548423149619767414999105671681295217513173559579465238314393252961103324993704633)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309522350535431527503637063,85080409377227024261376313574648883784,309522350427358332196891210,33426054830600637518580085489707595,2535609513438380752912012749389,50623060587887600788674860024290300403290615457631879148612174,1742414545682584939680590087007211588430416,231612340970099135967568057086686850316800661199535050503998561006289490455132,3451287879114703068695835792772534463618481304949026146194008900020833,2297839180797813478421978196582,6277676487720903782482902587749288855513729851561673140929,3723878398533872721526152506051,421296777559745039771066180614585395828357780887540229218065361604,276871759909884330202278597,2159197151871067814095174740680,2535573241235889101223127460553,295005647204103772118821578,295005056854223827994553036,127326405883168744682471085536043730002820829545273567514623389237128814812076421517880013,127330048846858060100934177618780272559463698093940773159262916852256239851234605707209425,21156292856333877376448462057768432283468613516906298170840332828074854695383371702244070088412660584251160167876508422646516,2069085621009077348776968584234575009327862,2297893584083135722607916264184,33797804220431612357369,1897344772983007630925999696687351317167878641047009352976652943485364508155620091,290167877674017455007476480,295012731618624761379269377,307098446130153936842042114,252573928226992393530623672071119350532,224885587420100420512426757,275656339322847180016233222,273244834823031467629718284,1372180684819442497272825006425504413002509,28559841361732000181847616044051241,1822459324789465032247671532331,28272990826266009135198108414624728789147748338668975183158977284738558775,127329380824651424351988466000139078708535932601914396119482070498691878558487471046175550,231610794493575882485268634822655479636690794952455731934575806501151526792000,2129514395926921918788456295233,15543055800923932320122727403302763017415797816006399813672842095558295256969436375874,1897311298298370013869867856192578303297978223450899419607484489851314991905516357,257528946796050267701947210,229723357652880235920862027,2525695110135119783458046683980,2416744297419774144175472290637,257528356446190116398082894,1881894954818214500703236729680,28272734687024407491388197968197881013556887832770717204955807985953581905,19797929666752245684287226529295188,167502525002367305317672434099403533143,305894243776030252389772121,3451289524619382998527171887813020863453290657916116059329406132202330,556779515473708921289367989381749755939325558268013406,116206239484553530853465127490886805755226428850313822840892347907635495280639712699060031626384976735,3783299521305122776650426035042,421287737650459802626927541991487214605570353727707108752166398825,170161873994424329635343754962667842411,1306838495002627783661404677102453683694446,473909547334149812540025711,3451243450491655396132698010034354538513021556367228053253400964901744,15543241082741606604222445307886968495646503765797495131765974301862068911674462481265,304676020473101509591968627,3451189146832566664204020683711584989654271191698655461617867929693044,19797741476890780271250157168896885,28041933645486076701559,308310177638429583765121913,275660766541468859901913978,37783526007417282210684,2535573241531181121590555880317,1897338438173685796116130538253988394453475382657669335448022429482156951090408321,28272990808163450847042985720780565182688473185796628341464992099790138244,287131422228313050020020938382046342022,2069085620035521687802869211678606472686471,3451291179765691178943747770068871644517434596966555159256258405378954,38483200977825497538421938685877976029235167428327027055211393967853168349155495578564991438060739800765897288592,1043089252608837638240281759888255112594684796124722877574501550978837066591932531453134285752,573444380625104035936615328420090768732029831680495627398590183503954955793930063846871332176836246285263,127330231001709475917000198489175217141509500700025367251316708995076019765831287496944615,682516887889975980555044683085386794329274447714757611,4697656369363330510976620739978314907157119482369600341425410162687412049689594692559514166450955016647650287,2139382856949876410758161673200,14318385253294828731191670431161478707661417461,85080409535713575534448358878604602359,1043086765506906848620146995875022448235344632673614321354852768010227388301473413570977770495]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8053967143491637035776939029399183547740546434091125668272871333274182533782744469195687203694674933992945946521252877278666440890167766519384212586659062095610909643234455791120933989613666935861796698704051362588126641111299086990184589617665883119773280377572144279567186891878858331885081801508872845723731202666638715041425485099930250096511985221413854653990414085694922320634040216979178232264197605163689333553522948297478277990769379969246045817006146086826397729659811649716520284912185966379926916680390231641744498952026470505749496581868557042247473666813414797014521715619927239390506953695860260180029841931808212794525623256299740155901415230323328736973885715187006478902611768872182016799942201758603028117059976251939609234224548272720315534510570130789186311416778159644292966520139802909597972160267493112809963136505600123785388099692649156685040700414275479871606772382108754824002386251642549298195504832792552384913150955157695546657337003919657462221244906364790895706968797752856192199241735772237804820385808283514107815183637715421609134862723998881585684950390080278385865099273712135094345228689857982892093851953645816877565717988681632185429015333296327509827400462592569549263858432988714979674414775113187870086612660177152890205651901253119646237015603464137196875169414540647524367602782955749382058469132049155679301397296122515740027469563781611738829616402327966644670609289645052920493355135050483145234422259846451279935233273003343343791135766475586800835555829032096101952199986953206291285226623117528132501946478056985086414328242318702362729421531454408404639729024664582146808047089733661460552031987177183429431860897045354542973525206955420684876519513180023565031531870890003113823283407573378947675571787317364754372061180875281400129528986064956321111197631006118611487282327577802459368183190728278113400314096044741515699577272116734247587230458565994945403501935198456900872792411060985901153082910131688799674748221443429710379979726060022086927381190439773158853554358084116076578670263626074228065239321262794844553654307969175523799274213723525552394328788031458080077555256643351585226630221333400811599653503182206565117012255761318321955954246730043198181682692716271027272805529202836821898546913652272583506132367142174601791601183846855095890464696199560056318624039290430688071713052792977760457967838284374223601266208243557669711761978433912575412594418426678753161741243868036122589052613415022878896645197074024031107330973077271942085654587042302054166194664757623899236430752961303534841273986408716524733452364661542806032359003181856443417849193525498219385322125053248996128398609674914021161198282121650494032517250708133615299073832017531392355219817406569013871895088807909106030937913332093655493869142705785747537908388736264494258543525549132075173280137042667482169858010410945300189826152375457500251963517673298069922384819752891809306681406131044249563860356653206794282959435633224425063686526782950787348513349586814382440638001543344880468120114551557647541450334280046726942275346276710412700336060228378071799719201882085613675144)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [1897363771779067261218078390026213264446765928009909136567536686927942749906709506,16950254262424124922146276841462019416537345028,1742369350956637815975769692281292335787142,231611788547249421535409959719996736382656539290961873879821420170722774265027,3451291170123940313746536979529253778806146628645873007633831904062662,307093872112330767941446856,3451287888756576536531664039982569404467674102561655714958572593786206,1219712916303547485588830417738209014066531,14273859983483984968069845238240573486512647525,14051832778584231554111190964042782831468090935773533246339817128522605134967471111013857319136615,2416750341605069359301768162664,3451292825471924943261487843582120213519012232648377712222568035822956,291384920277302867188100466,3451292820249082060274096275642003197830278927332922645030014628572531,15542774155660247153621958884613505152350874250807941364485082362362413112237967191419,19554233678300153738670968645365123,28272680767130871807904642610001372930646417797049404226174090198832295309,1897367389840144147989347068087631868245425890717114446226736281537521105176014224,15543018738406579537654361583065609762061907339424494922068674670586208113510803484049,368630587479903545216347810837300607232429153802051767273268358557,44998728408091430982189770453006568173681540226713973842423201,148888708563035618030463953313190555048,2582555280314193997757137390807267419540393366330712313998221692469706059688928076852896838503643744371785265717705321898,220755286329809999258766267591832677885336209920129661585939139146635080543674,15543040978629344322934556841287767699576884470893376880627795081800030518185466703308,8544974925208607642067157457089348705490006388098434338740266178593443725783225845267533069725144,8544974929684212990593200012388632662293036622294255646439112920789248087669156989652033701064155,573436998119911134291264474849110013325678592489548145943206145032226196250365374090255421052428779171327]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 429194566372825164544799753832206676458313698107339406020877512716347522470609233957299142455717241402442576059107130299431727955762738198803633433720167084503809705391467935156062617507777802891879184188078385115718501828595611066229596519864812738209353211658843678853527489608840938430376289618231757485627513639747952638323335949768688055771050940327007199650674503281181894465205702156933940980844960651293434335122336951267923687236399437671136564662600589601556165061041626377385711239934050076556699067058342156744986522155907453293173533601342572779853507134757354321289831841870349491673664187762984602200776366450493754260587979381238874837214804076150420405304802099552577141488902625033162471297499108568497523936823040606293282767483043430669513035052570002046593499324387009183070455017900206450058632361654716162764466611766060239521973609826891180320473593337611700535995243564918482479843057322118006640099205830635720105585148041373617955983853719811440274959839728610402969869739547592538616552094145282317925467613377358508513565276534624757781754565250327040685673932261712501987761453439622290984704543431309255712619985132234663326883623936160923262337383159363891644674354605374483269349898891408382254235885434364646912696851197952870205385530720182697972538576153933433237063003403840172108581079767850037277469454018411371479561584788947334186257108126697537795256301306772095677986728497489363147554387809830632206334435856570392792146373460648705227411412003056103981566376837137372865274166767500800514821454903644748075342380659665659500263857984590900390641391196181581556818779421430695557364712017765070232935815438304587588755672572278454995323247791661355244222372106167990523156576202426178721007939457699899146753340473934481188990928527251600422478968238965452726373980752420223604526912848897055826046819765961924198543488941246292370075805592792974430932815630657464594350357770895725211123404529335589739403369869334136592123938420313706317600401271226958538665467203972154120520899161556156177086619387005061352090066157787722445587861593811830738122024132214934620443047898306669705859472256108456522138590098351447601776721351254479652877706291682926610372308648016144228308027747445635840970208607132726622118802499095370110143141985919059655623277635575717634892879666501461078377520154842823615038741268426795115251699371734359450981355314524746174460676623491129700393010062332614505735113593234718185341092604837937384163915033010712387493070802679520956926933532112367808257358916648674719749670144372262271195111619932327381796719818965060896813042022192144531382384305552774838210908178698094597562453646708415298508234767803977129131549681428317711183912022542810135814969956905180515750774393342943055527858836024381852277971970336323543616712493443263988159505487491300161917109140381901690819665123048611136276)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [5709671416650001182430174320750046927195123356,261154690966963866065612529,295004613916158084423200589,15542774155660247194066820420717342688249650359220835629907398934569604977830585610131,231610794695829785746350679979291251359508296068795721761874911948165362921372,1043077812534917617510456477498602117435179748835934913827849056312092284319864981851921624996,2228553225847589487036609441701,3451287879114703068693643540316538109322305416114558403371311001677810,20446778556403668273464678379565046,167501551337761561508378538941003739131,1260210488314707084274802241953455818719500638193692671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 395731337895292107570666251837644545481748167943922846378588229990156803047870535608040543649999586322081831407397005272215024623999128370898748272563058910223191387669664571425482995976951078396726076103966710531763249684349489286352893993163284400781151044460624935787912367481466157161303130425575654763821083887972180164280970125845836256235772620211133223802692827392235941995853580264655044454892497044513849695499309949900895588106066308635592355771477074721263326538925121383438386771869596280913693535610560167053661356251840213687997382851735804898519952015403764157825391283788108120361900835785503756544672455562257580144062223490588575118604943170917497084828557147044572339881729563867132926658346492271070347443611787152113626624841680350874739874911179912432522678752459790992423290622034491589105305599167596319199521040848326180299162618789674680054471698953186182938986337743718375413513891587214643434989567288660620713834943606717972459123330975689401620918078233473323332294272201125477082450861873039386553817871122609849750273529072011242975529832042835427264265979293154685005253215353466235284728894951288626968804531246396901582583168441298163285196557499379330376897550756608842538267909329841048111975815929319946285107487037163315647823099294055942281165363369880415239648765142168398449685146145488187034622290293292443591411499462139610613252990173264631265856463720330805161483954998201844796138530930323450870860952288072551071333985513418332541428077534439597422791174364294682284480452735659292688323213882679406378883651037219939472132433812896634441312427301979132461446954113803368382944095723403197916102223082080304404969971799110161236826041211869034036254426006574631722245997571507931693200571802935236404321068513488092957459049567720353382716836320243221671700182912588552955882139905809968446789893905574306377843665910203620265834054728124343629569422399191726205495523427442910401799594007975230656941235547715067411110160001322373279312320715306695901809511859250850684718581685916702085683477801901474233412501450752038027262111364090814974213688011116364920593346133474184629998971872134488191692591473645060286884816137116803999535810867193497382287699001170667064592123638417306175867972023779687128908626872191978388345062296551947941981780274715054060649224215458749604599112651867732062087789860619280119973226559310354065325094635006216384776996182687855701862061205178014541007238893518931455433266990642546212199589470476058667009514797591819128484293757379305990307829791327741947158382402366506054475992320955268275796579936470185090386560738039246190771922412821098104371225648734884873179284087730517678407278826411139866472784208631326344453468057998910982027440629931862953047017674383609461410944370231336785562913490417698785070566839554728700552568803945524928621132214466065220328)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [421299789930994026940142033730046155883451203229462370953129275494,1176139492968509768334124071705962631475309,28272842526810874711743410612091895048430459619915939469608976820493791346,309522350535479910310228085,231612340970117242745319139651560830706412718774518302102005483287100424892534,4697569008653936111515017423820108255127350719697249665508000125293018764717713731949162483467336248593690779,56520026274153200638605949181962931864069553972172299716808640712251098179958561620580803958427757250047081918626,103771166070794990056557649614622456307705763475621,3853664010130912790773470941859385490340669125001987810155831030224823344293170553539492945958293293697273293933719531699,7798820386600708032868696954088746104133914388702616454753620390202488546394324877425228009636833088243970236,28272990846015277699126132758626210630202926883273856181001478054314160317,951999792881174004599540584048506403629995284286080124756478145455362934255253714452472407196993298051266,3451289535065681849519806846399599809020714936960220136330719136755909,3451292827881522837037523175081406085206035322543456175098753157345478,290168910637725959495102743,37339579102378276303193,2505862679259589916954194653591,2505880809309907299473466864076,421297379523927638454728720786907644139547419924971696763876323791,3451189147836927518669245319951858360253706668545587842245807861314046,231612119992894635975448160833730162007880885249976095673916907225408496120319]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 79481226041942825025794646759506939138801179396351794386715332840637372407904628767909007222081370331782344197769613050525470257810025877735021336667380808681829824765172233399291811558232247670089552178075420360554607880938372967108776726354447046197072619046651362026123842581955263365694701983395844629004711331711930779516702899416909761689455768337858514753368429084607094053349430713845623967233011159247225415193310495439094467348351692373694675031579159661026721668218348963551766440008085712509769900117164263712737539587750549851465768009594676066307561546090590335672399762281287417552918579764106024550956630278965082393114897481148571974239837639078182599923334308608103085734146158619982105388322802030700192397695618838679964588501580318823143050586214143021761494873533802352863539044031884532298590129098439438093084352258366880423761064383909040669174943274756199442328155386643532964334870133079492709635354275044693748414243527072954435975973605797898008366215155884298393357832720318987691316251641054554888214299782128233187156897283492522857584212348868241142224670722334220114529551314449918060178383432666323075456739144400085272381473575757314581998718045766402301965262220689479557510659457349981274271733957031605585800905403797041572733264471335107935259147384526123120694970751225448864880759548780204549100893406323414202255061032930185935392163688585188032363894282583979127774291833850709788614261300217139229847367331439223930742341550315706130917777569807847867917834061833294458892016670356097166810316288929150754639096710999464437195562405269938793891138496946137680452375688575095947033808571367126563467931075083996780780891528802871471909040736626040924443584772399709912150270651293272107516317365562668655994048954365914863161715610494378302666642345560950221633347519490022619523844138792349614310969666859866870631861391559369287362103963307033754077452004442472967100771585605884284652286379871282821157757538255512013922140862804959618381022493258920547965091323339101071656937280531228456360692879379393950548092104775372838616501183081013010241694031823314463902979729430157090387371957815189766885258187590233611884128166024983437778842417624110805440703066278703324472423715445456271313593868155444247115953610402370019882516943316495858257215031832399890738989369834001802476428603072908176691513141135566549356037001744597742361781605916040580005473397835252999187654597400917987616896347988629500812811262938575397112617523949032390283702778084162475873601658288748685043299726997017222552050104311867899008532923008731354458120674742520318633385728171402530253301320251766375168370538174640910043756252770978148568821145218324549175046667511944268026052512182134825834910203027208561356445398479002601054223450919199687199837569009040240782777693662512840904908217932381220392473857741)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [51426725787409643607693976410597189172082728762817332303016775,25231961350725362667305395970159432,20771693301656044936476671410975561,2386991415808124235677608489802,252573766245130196340539482967005639501,252573928345834637301749856926650250062,275668147256834132020081487,304682957223349409549300561,80426164161791442316270599013317653333,51426725799382630931335950606986281639759936874154321821741910,3451287885743567703546056827310150960664629636048465549079741767529359,51428221532992371429392688127396103195632575554590555232973721,231612119777154173545446107757359011294476294177333092351209360614768715412404,421294366515094652847516048368463841095080906734805817933050065849,2416735828444918131140694553530,3451289524619382992540494824560071219751869653900816691091055689249725,15543233682906165127635823899207975534786006428467504016296130152950797262732343030750,1897366486871351452839715975877301362223854897354929236871506551536256698534507506,28272963879484181912150091579987166211022049193874235704520339746055959542,127330170330360066505240527561341355905677378272506111937990282965867278166064209557631999]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9162022970072225903240912073579888828139003030783823796388843916608429724947912953087585304371947770448302497900090545981945215703378490571313702868053894826529963169442010945563949717524515692762574157748883081176781502530260577966937005250439109926242944352049544843370238311775105373209125208500620753904229358349057843414740014269250257700734678815924337190061706961495512752046353946372994955055003801831996061364623739377609234813111700042264263504797946036376615571755016002650439566627561555579045700053230129777192162232021046741302613849581188352586350721976700341935975900611904615042887275331546138067019553229632117240382063043621593381956385450420868531539487790444913874560318150258374260220066368904961295689845239859973828218997543110311367500410493461865682417308135779770771914525782854145706199599851556293096744194533438654742839548806818770105795644723136268363872940544628383703155426915388978877883808469129889489056724915492173844857999817647203449332151623857441224640697828942606996052756865074307761941722867760875663290649294017888035516296040642407286587239679116745177236683339174889455924366257149238553646221833561019445341935414500580388216531309091093726017122421303653459480534290989621950421951380386735477073315934145037688242782346640795069587220092181697461267877365888692063431445443078718641759006077088587518447079038266284413823689227519427104205862528631259614325487201679381594130040961014311219411573620500362447825907296803201284564928650093572511704242385062851756222829808202539607504873574615791912448672392776637422735156319534176836673395812698854563306493796362422201927210841538997814343316690687582710733200164641808503459663807731390472569368261081201860248390766283631781700079719789200717791771964463003356146740962161001658445536552260601445410842934183703367329366234220481970401637241772896284325253050599039729728302250018372728491664129056353998475210420540186116887125768556625257356814996008742333089842961384470605923708867397005807207261805793002781268017970875609160218501524839388093454927846122531424698125147234270505479816159970818880649767326671467689092179503595116237535933472044819661940847748785989944584003153465763055205464960981229705546689055590955009610088338753076111002994649274216098274096179269623114201851388248803288479585731781459262977782970367322639821689095159462306682257675729742208068141644662930111823766767448585172769148976408183751079186366589749961348221967782891251853510812080212796398796403611604749679718585075917784616288551336367846142282152879724734839440972929307551081911688702773523047613742656999118209494515224811343801934409313006618184747420307145821925050821235942469162246554485602342980777386255174002169424038509527162594258790582017927274346184351388013623839842933388639351740457073034892332502306)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [20528274684314352480884928457847817,28272963838339135768050633283694519500849912916652574970047337338139227326,28272734687024206109184231943808539517923594654860696618136309837065008320,167502525319324692124102191981284439235,1897358339938942571769493638077682918098578333048651861827958926169322401712485625,51428172493133967371708311358417661557266963880593716973319496,15543233627716708560926173001330796357473822472054702490949805917210582779297465808208,421287737650459802626481510751966551003228963099406101312669922642,28272707720497128182252305749054032814081222769205339406818032961228551508,15543241076410000164550857326802994850575527493396629789840364772542275288502929110361,3451189146832566703120886416401435420302613641416662701767273944626522,1897345678823789643118619653176175235669472011313441027167836124277274772132246876,421300393979502268076553878655252649478648985319664438116627690845,18499736590530773621099648954545503,19797969280834093634738913020622176,2476177509301538271429878003042,252571494337839955330280902384207967587,1897311298298370013869867954329172006194749913385149493030366547645499270595786086,2971186667128732985183248463208,19472975300166533287449279930709355,1393916882861780725973126196837792321844592,14686098824923804072133376976303475,2535592584787088871020418610548,15254224195458713541794656292779381,28272990842719648931875551842700321427307809243152440322081058854448051574,127330048846858059548686630093285891829499035832507404469374634471407508460892837961971076,28272586346427641005110079343629166494083675306972966985742203660591347157,231612340970117241540115657340959129362657149698137486060462850290953214670295,28272963854800810794402768191063626994503366923462812937654321251582129625,573444380959063888899651085564517187904023181396574274324763344002159781426527940479069159914266357052920,421297581519177691578132592073629325607870977995228757892193498623]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 9881466194002410732597583945322445408329631984150235136167933820706340215462224138569116411500020788610394946035256755066743572899740944729061890211356595732045192185169239965343485674984768823385500205972256074037203311514650187079057627651754637114407610731119455979192474134396677671091887430320840481386526755304467685800368993768898061996625885654473987306874103628475002776703184355781654934561668394845333271336666840461678173239988962164761785069853833045879411081373354959283511934375579944964511169406581733715260931653196409221906927468181034683787464834125948856176439537255830163827952718409343498576363084773401191300643214870413177075578615654530114003218062698819855335257316986744207069079078849484327950671732180803685122608368536001181246346046756097308010652980380265961724546432214012100708945580629325345544473709392371270960637003639055015437854932972585577858368923332060667474812749110303574902480687218531293807947441722853466011490131870375907673380426151548447834215213278789069030047058891085087134916992328266112405330776963268269795880333807038707525300704702047654240350228641805273286806972302002695249551291777344010343254371478258224840323149777792394905978903994090825933687879857278903133992505914630100405580784087927972470912028007216693145909528040084359713995233668001312994871891353893973276307970578677166726279448921181162640563707764581689027631038120750901388345863370489865757868021583880027659994300173241515169438822515578546268661128910432081129467273999786223874574327043582248898108380692879330662097633436893650775711012046032843456144212313648677514830951283963556931262976560153945752599932664874973104244617028199403446235117884605757955147303520533783924213596164042552010077296608173962586898161494276868727378347679812923494437055090937768928498748764554203461752521424813636998492863277963373875865913008947752879191903616994921361550426133576005116792932531861512221761578995282347836867432891454026389729105905691030901915048233966378670079014797407325124567138296067492903494245255529755324945747315949870714663742647102081471404291264960239637563241461609261793502754683995931199316066492454396818732665129932945350044050161730561951471128316160886671908055883139128607988095852056723177088480537271730185983289696879398310765566184862202548400711800891085842970196678422585813960213871602961303315226783921986183916004384810390779691087625248121115406420084605556601569445668704870309260162176215396063500443981608057369579081297188128038694218567500233306586659931649481077704976327055522193116386471047934739675043801932388769395185542538581933218406990787445426747110442868677464536810291431721381415726419379151136220666936060463289952097815150058850780705071685074463014789333589332717766849923927486919360229205291747771539023479025961024516045752708826525329233575888743553884091843112)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [83086648750900355681845256570205648626,1897311298298370013869867954329170909488550066958790183977365885690638398858737434,20771693327045109849357416224143132,3451292825471924943259660921884963532887696631828754459390222057518939,309518217960358054099695453,231612340970099140989445610814496049662612017201260489643258336847873585362783,31584104822205691115360,127330231031352255952473073445048176952940863567646159724362864863229898316982304287668076,28272990822975000020567668951727875959471291341240050659675493628895999874,2786652440789869989418645907364584512424785529538903169937201265099317623906318218,28272990844366559265743347499742475332716847906015616912912031852427917228,231611126074020833876817757059357723933343527670369550812143923119305433986994,38483200980066882718679996304961689595441618938355652522274776340080021993780258316984057164970462147858702186490,231612340835291173502065663949888267403498634004257067215331930048468257519615]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 93960449833798921583363744565309536364231197878842432223536325126078823565613781912955476732127605701546715915147496246746361133556411333073212075798999209857325873469847084239783405358883059200166457352312173061258084183521350423346919839722652701187234839309169281394854370296592505595870706299606833655740478590646178344019809244072405095725430406013308243064737618008504482325315844937602260522951332881511417817366614075660478695804664407410679011192799592276165851903597917273610866446308649631288309068493410805070046238963383044385341372062854585315045484798991739064712322657279693842941560248701754856746019968711189482832879959776897086258786031925257868920086535456841036579615150002319012974754601316971620268675920681396686608523368424583267132563533906768968501357454928392127102777234673696863320725513233928512937003900089413396323365252045775859515254393072833937952222998730729491366121490910391473299729791570469285397697550525247524739243726607182428218904535900207539627608427452812939802170925179305957137625492800772024955259899491379005257484303276437780323584683640719444259767459533323554615184895832140073248080696541508477213114733112128367945147231411245328591007287050707871792862087683783002101511018586507073988618217841767564343929243603310643101994450325812283509817309519975320088799696651220533388318450410749913138664683238979671244028505822266125655120352840484696006269692191497094815463335428057055763719108244768683261429017463869021717067810741850855379538848309153039510980622621782225691780101500193054414789360791750951068800795328457104026529407077096003602177616564564492498494751035962197543274922955833947128242853191895332825102069928202501317630943552455908761900944265228243671797041657233041478700455684125600840349973024305732587326686727318171912505223550158559606257747746776886578874959942048873141582297289917395697185378395013311447350810210625929443496238967969641332176835368646595589191246408732755396624347952767837904998350469387768029253346755608274183738000409166360612955638546633527485863113299377373813046008676613688888155164199006937923880430980591382485426083912268414403571826500036688534983470792179133272266171887098854733698097278641658489185714991948138620714498737154060695251237051821533595588299192595193225429392733234735528944511953688592072252628636322344062224042833052272587741269009139434714620311410296793199661377817866025450796083013125353330090892058207339794782201440316886860785087152142272876774488568291663978852061289943128706829677418356568745946079158899060766398678177708944390252159407822475967212782265566340048860448718076699506697611474351208533189168439299169142829631896985460119449415412830482817623785277391511394622435192579903443262111363267491523437683985404565027292917342087834668778956746916108)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [766335836433808616182557345210467535183934344572713162,46408252830416905764208795625849718115499338053893,231610352930115724238369941424613765766241944731688669329352687541316425267507,84415795537810231953065727845861964125,15542774155660247153621958884613505152350071353198738547949144556170055101234081380718,25962752096817538851017276697524592,51427534974987140240246077605423051427826955232286542616508785,421300394028506205692967819768245709160622227166502467794988087666,1017791214406333026447228085247235521181757004785006966,257527913670269359289579911,421287737773062441244027438576403460778523309582154697456000874949,421287737773062441243938148481327211772519122682039713005745125837,421287737773062441243938148481326967828998278486042873319723547105,421295169984131748485776817031135864835174432433509181371859253737,213351479155282403243674158986832919019,8544877127586264066163416759086416753072073823790169696597668745271494929324942343944082476153343]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 37487656430709346608452681265098652441606427712399579971473332093745982193479282073323122052583974498193272868112919361105266115195403338269746300693549358624375681228578565070353828771555959525865205212306175137365373979721734918812749695757617239920103660570981756469851868773823422708584436648307216962686945876438785923347427078562859613161837352143009067872488878018455037579746329300250199470260639196945914185418556979973719677296138914563432362700619346799039192089117289580928074729927940040413399115794783668220479583759516450403676493123698358369146965713387900730628142105089541601943938890095433563361001105141743993690408051999419452543827710994659263286453406078384119685553416290805831459415691907004205790005965742746712523906720297809073447912368487593906244511766353695194768973172050046471042234742898980285537026982368491835037466881123131901688003437376706190236789036952975345052881940793402208169895750348581455823222572887252795438878110507605398002767915504263797471373396539979173501147184111745757679858858872169313669815859681241310031383197506482115606639776313607775194591895047911030061977347688999423329852661610127085490661274864707552786530682365838918673139824752391461657032181762759453360245707419806904283774069995262123725869009865401896826075860425035730620460526186864049643425016418226572197643539509257987414817496620448484128945656691756252035260775806112913309339631580482896978526398221316947305223711826370014491027238694249071939171931714808261058085667128310176993486447685606056453053963449036754024951848898049913787188274170392525322452596138901226093019925108371408020118752959075719961522120335946716847440117598713170406505331896818465022014545160536082361266703306961026585733964509956087792758402277520910704613510709575845429781930776955410188590816211159696275875750778748777071046033859751769730387022336320486329702693763992247443417365812711222144244446895692243673491264799006672033483570811631600174793121829360366194345852726492424149434995097214962945620213289749104202442832251873201268865871545508654047278995387931634909809640545246294726252127334839312341707430667737671817947486726895300122655035100451714135578458069310488946668093971198913386528348637995265689360016551073017460573481134446703030377763945548456581794565445032710715938386340215411403300103205972777979303800174704939699071984455839692821802085177386537570232855804893646224896541254357474255752560498610799304958772469376984992350139504373147833604048805988298107584035792231122787036784037522669550037862076229638774683731671495986407090206097075425243657114418984370722523014352941995134810122818803502067419512347591979534461525635085685458033100428319386830875889008131783007316711478148107698142893599774715304888615638406044413318268964060812327788891098841143254807441421631035034552261632168246757336244585515734724764435858869212431747254508908)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676487720903777036390631314700471534325841774953544221,10304702164988673973479291074099742,1742386631569917236439899680326274778937889,231612341010552224825566719206187736503944317103813453096626628053631484475943,226096285136198762739939880,421297379523942604597405670895459221728763474767220086871377754926,2416744297419774144179230391087,3451289533659439436258389874402289209929142501196915070246989339736881,51428221643739850027584939989887007284142231721177262712601397,25962682755250377431154673724079000,766317930629993126211194856061736033119046939611216845,6277676487720903760704831104809227193857754975928507612111,6277676487720903706257658311759500071152407495967165561808,421300392532775590204172344741489585818678875835220132173448133585,459410260233473144847776722,25962722369331634563323470496054227,10385831793729217767115830553131993,3486193911581033170746695662556,135287463544544708493724081975054868616393926619271860954254789775787364868466008111627237,3120275696176271275340613182928327990697585944316644409666158916607905045219326975]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 451057791615252545719589261756783417232794149785086698930582552370011648676272780122832355895632198986182536480260269720322967551071093509566913189550551071592040670769119299418991453653962023471503131464374176087094096067362945033242413835517777876581701330210924847912412330607184114056145648396582986580904105914852382156773956628598769324266710145390900833384136812274793091669692621016817839532554658472013748231268205865587002725819971618935772694298290024652906852445711206505720727266777316564581883586669587565032745065093387779215921487646125565024503871292345862347399701351766843819448820759320052536056738867610738929643897117642771250145938525162648750986975166323726540727320047151162860724171285039149399774075162858702312636122971671050166302048084352704324334604427177014951548814880321138686406267577068863051172943952209252103486827844364394611162400284302983710007890609978101251680055351677906427077921572152891455252296844767970503300867444291189795597381862112415522059535480988968091583727634795028209843946557978413845034581163266754451516701492273005740737325359615993669099213524303087293164780352224128159213565825310185974281239601861161319001530310734077082953274570409389546058340606475767842160081766354596441050791564099633760075965748589354160361068668752044829535358722805615799507549115355520234696448319428035197772068304689596961908113208736595225603675344824259829418885783611549413792877667485555990570105586644215882859436250035293658754474110382381106781488445135814106112887225825411163863724422162028710066809204170901725116470265668248051681403184469121976126042600273129373383902526968896889302052938223696639757425664469243621771113143968400747245945371380585556403722261808850174699357236356686173049875888512483338765582404347237942043854990983739374166923506503494786370240151316297699689164700967126711259916177300071641991927796466510356807256435423133374780818130491232445798985030788952418445562776169965648597861373897409617934401134327132133433911383519609779721532172323211470907483990495904457657946654651539360304335061020228276954259890470749264379175478509732389205745382828249407925258052482066113016413429641857562013406817769275511262745486926075451930671928475716736903271254713683957661469093976773893478258539183923656962566972497041419725445889234201294318823975710579604871654932891229820444757538829469492248833684692581717225533666849937780307623916143567876295583053019517929682423008745094410005400712555064485801010481425660075467807202307754424726118442526523535022307497985888427479638330640035877585394987099838498387336885088975489467761191651908524913432310395540105167728146608623081159445964118931970077263521729070028235350917752739616696005435924910846393742779583754337129793893045537111895079498902721858389923499014804456973259665081841380926052283337698582107205324236541242417616)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766317930629993126211194856078662027647383860136557839,304684285785520988619193616,51427633054701755657094900914537643939706808875558004327365905,51426725808363923912864951555294892480220219507805447680605458,51426725787409643607726643517821599264575212725128583028063507,51426725787409643429271679273275412547884797610845145834372372,28272734626135515561709017518958745942141987472954928606999066399132794133,304677644146914148392287510,30107896884559181430039,28272141500725614790280619810159699631977944054477071221739905931719654680,275659882268902548737277209,34535439787401395223834,27451890063096927403291,232139881090491989481667868,290170534095339424681737501,421287737650459803357678344321390570233829644759313029625348537630,51426725787409643429309792893835144101458638556503874397453599,421287737650459800434496701811616075017220292141331112681936960800,421297581494720642573265506756011637652505643696907064264388164897,421297580391183170828870029900524384105291460832645480280967003426,421287737650459803357946024044499748297513164423312432673669954851,421297581494648806844787418215776090135607972953924935868035808548,421297581494738601505385028891070524531730061382652596363476253989,51428221532992005830970442282895932636608632411464576386645286,51428221571904121549496399754339490386471488739048866360245543,421299990798270513594231647450452396232084655995581581917611277608,421287737773062441244072034622282651289790965604706275270721453353,421287737773062441243893585104551440424535356546575337112342543658,421287737650459802627016766750352819800445969835027422503907540267,51428221679657714266629210107660765732977603212241460888780076,51428221661698782147107075048773886508559917466709361800690989,3451261551041908532037778948347418115962110782081609907804722542066991,167502525477800362327216208232658156848,646734717753021384209930730655911695077265680810966991008650378550,640152699523736560041310853925682293057334737348432671555255942455,666480772440875856715790360846599901137058511198569949368833686840,35421856179289668894010,203109130884984923456027964,28272721146162182108991758437309379819503837821907228176698800999263812927,1897311298298370013869867954329171275131633690239690460675232413067540271180201280,224869795854245219969973569,3451250032510031809510814022790704780120110950479955324104487149157698,3451210540400631574650472144302758838096456317269775266828958735187267,28272963828466108448658291827741956487972439890045863795314469605125045572,673062790670160680884410237576830925819084809207650048078980496709,3451274715078391621614770131558260209665487707550829929176480040795462,421299789930994026939963611432908103940081273838175136665614335303,3451274715078367107672792493030486156634961070755206015911766361292105,34977837320018503056714,1897311298298370013869867856222518992464753513971303311378505205097264121331498315,290166990302589734903627084,19797741476888418943878138688879949,1306838495002627783660961901197088123174222,167502525002367304874716382547309673807,231610352930115724238369941424613631890990026737126082835576578875308714671440,252572792570510914065176166085881150801,3451189147836976561524093332575911685397850741431534922399670298656082,2912746414534041720601207107331039717010108963866768998125642713350216653869071700,3763492480381300654498920676695,51428246052918102012589241596479395010073340666242008609635770,20528215254728510756178784722501054,25962752094399687247816815367077327,6277862067006604249583647655820238648690593343045777669608,28272141490852385966030774358250451088456521436459611408778234426068745707,28272141490852385966030774357804332718705105256899839547207914089156328940,671417286112839474842255268394274954725945974545513668481941159405,645089213195700178167775761473357346646222200695376390668363415022,653316735982306208378550607386144099171135880023544289985106460143,640152699523736560041310853925685295131273993098475651078317587952,659898754211591032547170484116373501191066823486078609438500896242,671417286112839474842255268394275279284118549932651078951432535539,651671231424985002336395638203587073224325719545048120591249227252,659898754211591032547170484116373825749239398873216019907992272373,640152699523736560041310853925685619689446568485613061547808964086,646734717753021384209930730655915021709377511948147381001203400183,5338490727833477139139753068163787298588234643731917020849569788771832,28272141490852385966030775820153545393728660409885695173097253116664790521,646734717753021384209930730658574694804000439561642555839899155962,28272141490852385966030774357982760461023289173663618695171590734930394619,21371255125781318150127950843062077003110995415365259031058634903670246506953263988221,28272141490852385966030774357982825804544037865032433673728291963438808574,187009079664235437697577347262089200331092838772507471847697437774855638941251436257656319]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22831191819912816711864403428293673413384214097372697213877866175402596708982530995550068634650543220656711659593925348513913823852083008186996532514795608138433899333715321997000145193684436418621145247385403640038683085174194870702615895738619534477172012437755905095634151287032792783599604063218173903459019051695098308848858544311518233551361553882446573761991211782373319937551922899570687694364807854452743541680117322263177645744906819943618268234698396725553314994203463784553088814624690606225241633673227294571589747595979559650787883463507782903533747423932708975831473682238872385806014135799769511616521545147535983932335827853377726283877195557550306652161602077809851585370551884138547061856867441653562603695594392985359754965038759235439826260633888534242125907074241261551085684799760882149444420708339158422718621255974243050925956897693896465416559551799741713749400334301745521737041843917896208941988791809198143071255081135866772713039084214645137571783364114938652813451230770504752559649021549473139403782760483391596217541056595413359694655384835957085526742320016424955877048433186420438791276198590098256910223949990489862293822369494860045759712676932239182750709454728618337555708658058378380285060466193682679782218625847199825434748336471129301997147465523482005824149853309446307609620814728822430004136509984715477617549890266226853212854424436701866841192562356855360770508992433984378687224960017159074898775944990287156367984264276193103347083824291174331860263148217171491789462078870148786577856530953144694942833100270678520925496607145046298885978968514315525700157002432307736409031576241934839096583596893290183207725583353942596999720272522494736601267510297402486424582669668200000949917051857197317817872717332721745347087360487082003771725663103299631173939537100939003161224223298281303979458494777944982704095477103854129002958657407787375172964362624530203144931506893412728094033748301925105183088851465484664563807045233062525951395244011584934417468491355940139173657463792492403513420950649313144682732755903586171723143907140225914644205752529270206483852074348741620477996469543108485308605964844308722626986488190451794588334048540447491923359425353659587778919228015475308512772890850089590266302565465698554104386399585263880312202935601350334004052952158592778440293087618953587658236493697712626545302384910456678174245169340205911600004643612196873447167550191990113142409276397680709803308404838066630012763329471339393041056057360822930647228950932814685122520283455302273342571754974017848534879511449920801233674074608171997669162857848632565528241915453028333167478665884433581492461462769682179530214647161677476950338923689463889432997648673226219418622564960784678805754008317947385450601128686266983234649525238167287079512477997735919766316639727502461118735414702979351958481469482416019006937904293070863400029241687506918664438052969052933547477070197668099627806090993179749717727167458203957169527814966054371775395345804482161461204277014793169223574425174882095113905937200042935727479682825843478578657071803696212720558058714862732384255180798014824511542322911770794660464857686123649445319337220104447020236246658235748001532440)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [22828256794950614953317547273204248087291606295472103497033376215150853675009033813504,231605383093062745833724115518697665421342003203027784852495092396568991415809,231605383093062745833724103539133718128728343202182195219202724330700466699779,28272141490852385966030776550904276930940206299576970857516114830512668165,2519867467187093475162738357892588008649917760148249132455721242223398242302443015,231605383093062745833724121505008461066364276571705286838482882306202649148938,15542774155660247153621958281864580067902699926316372158500660261595691353415707704844,231605383093062745833724103542787962947357606685890681666859446894583645912589,231605383093062745833724115518697620787167881457914838895214213866242859351566,231605383093062745833724121506470408838364585066373525107796568183223217602064,231605383093062745833724124500356691365681462088222175951869732631228367945234,1548316447457362908682598706777456206049203454872481478318059671041349120891865237690809728540,304676167236186241732951581,210377886208024209373019678,1897367386195887275503683227701513227230691221062711434864930923077139394129215008,30830530399284500837718460707814945,28272141490852385966030775820153518141892639676862892290858963445922676263,4090275999424091673941211463226,231605383093062745833724103539133539739106955682966405295286072811900336094782,28272141490852385966030774357982760461023289173663618695099533143308942916,231605383093062745833724103542787962947359600771411923568888810283329783774793,231605383093062745833724121505374282615815578452109025637217956372383360007774,305892030166734806952230495,28272141490852385966030774357804332718705105256899840432759738012800040545,5338490727833477139139753068163789957693263320880516282030002390613603,33945288092232380038756,51427216215914640135276424787114890748443359136559391547768426,301050276248127121098686060,421287737650459795684080955686469138010912769104082259674414235266,28272802098405187552066337787909680591346223458227315829742818605063388803,343786037064773307549692392520362379941227534216956300299872482038918927007394,421291755240772731988273691189666725647741667318871496903197900453,51427216215914640135287315819051113970671590248885679700229895,231609137777876783763029536406263076886004682221177152853775033508178242223880,309522350427393520863952649,2535592586705766480248910167818,2535609513438290645730796748555,33059411797997385596686,2129510768263911259776335068943,270826244899466171747712785,291380788044465580995559186,19554461489490527630727344280223508,24339891873029890508270741239021334,1897352912184840452412834708204822934894762992326069761869093790918676228718116631,2436561008569273250905637699353,421295371390864625917745179696145009570587939665302450540915900186,421295371390864625917745179696145009431938655265339859752213987099,421295371390864625917745179700797551004171510926209115814070501148,421295371390864625917745179696145009471552736522472028548985962269,421295371390864625917923591118866718686383454942518285156932828958,34093528557769791258399,51428270749450960458541927152408562024572050902360516964826913,3451189147836927518669975936949697794725602976149779367462826062823202,31879811257309774593828,37783489987423336546085,302267762221753456221339430,421299991877219211919440153342108730483326920102127494689010401063,308310325320554326405627688,51427534974987140240175298873103496227426868497901099479383849,6277676487720903706257658311759500071595165408921492832042,287759176754973586400722731,276876482852898336198147884,280504588657459513487671085,309522350535453520957980462,2258268626773776076794390757167,2505892905800091855576773017392,1862087913304042560185091047217,2337507670063300966395765473074,3451289531047257784185868320763491150006092885333566280523355266137907,2505867515848834523959157997364,421287737650459795684080966578167878999670578913081054773824634677,276871759855834537604071222,3451189146832566646243991278208351263142659096562254951580395476270903,421287737650459797876601189426534095745825646650546041212426436411,2387036148129485328607315803964,30505942512520507894598563736076093,28272963854794181341262693705913266351482999767528321110643312405819342654,696981372966463275720961035451447728979778,1238076662218841188254977277765,421287737650459797876467368617135865892738752452062139957203877704,231611788493329527598384310890173748225265382271725552502708759602345695690640,421297379523927638454416494018580193418379821907111486403378069462,14929656102436279525083733486223321,2535609513880958460305370595290,2535592586705640326683054882779,421287737650459797876467368617135865892738751714156321823523782652,231605383093062745833724103540595442795295949374084545869491803654662311034877,2505816735355969965396574650367]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 102939880826579315976644379057585788311389001514051810908640151720658193567685642595180521594777836181517538935608269223414362384211076452236192167035548347025115089908826310426726233346373208223343527443132245426212209089236049313462024484891843132651688281421713059298130714926302774561995960424162720552321881400162418167928170576292092192583747094056632821217359458903014784043033699911775994180437236920913386072522821508274517106950603731314080538492757957145874423586060390389697617905587331370134872968817581957010614609363901562098955331526126405420431119483026289923655824911048812448763521456484611576526222732913549878139477305707828233324906551230078717555808868302373787381408854751056315205008412741714390138438481547832291001264813467020096233994480900652733371206398135811453000323641169039880140068872920858794842091882008727612688443508228933651873610941169259486438136469897201564645134359720168382556580725742466820643443796676410314835836902546617132146864470761589478213652227249930353298529865883902526320215097374961770767370670041803887388002828017837182369723145709969537380474011737684923304170634234948096953362211041856110749254559931701239208875927845537697822608980747787241014509117864248767700233539121373040083031655872760191730279393968663435832390987808981252384618752462774813251955964302644413425421219712127161431711304611088425062510538498216922922739760565054660100980862055878840135569992338472104954791764779880441830320405703128154942398434342820714369625921521355747642942837561136363610109226902139179561435495215015441980211033994671108996665513386121644454962352930255572523729576239498737828304315337937097120916150117687785311557979476248473642234345060254690011069278397644247553194625748850878953822788692081442039716953435133904131784501902218819665347840405376563953830875547799079201033014084911979043243728976009751898329414518428008640554753422109674173499296028807645585221927999794039993798114363247335522315911712357520508576842313422053961415927838443557363041919133031097635656453021966522662677288296660405080748341643559494332244149119152141832127222066899513044774804279465811040096226996325125256224127899377118792326120839160133060878097003143963516728883852427681926062308386131479595245601517854863293222209779266442839098122725658033318422865454525349107484091245920858475217560787552956496434399705432867877512880111117803020385869928474153997381880201598057792891004705675844450453808031907334126526725950981333445549003877406010146777193408366306446755107483132420255278199444018699690393085881032111539254583402082157950941248842596662644027172484064041376299546468059503837416582898906707969875405165700986743425136747373416223421162123910346290237693463197746808634741576887701776551333096656145762585912216433738557688582827991203694114975743765929602296747692518634467124897395447123416489431630278107070847621905028206193927725546084641561635114794953197048687760223811510778443992598192342620485302050780929236658432525499840162106011396494283327193772697521093061171461218197018169771692539049372329414935090883686110847698708085285994965038140)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [51426725787409643295467208083146468004484710902606971804762196,212686865038479993867570992698153222229,51426725799382630931319615056935379881272095771267240064630870,51426725799382630931319615056935379887317020233427146182148185,499301269460948690666635354,3783299521305122719464814526556,31731660751601301831775,305895129976414305964146784,1393964741804171484878103256286036162003042,421291956108046224391374455961277246298268565425705474041467289703,28272734687024809225911238990978541412654703423900382141341338634596302955,280504588423245939216597101,51427657640486404530974753380877076332156825026244043214864496,270826244305052593585832146,2525689066096335495486969790676,11240795234484431973577821429994818196145619157,289508495234781340945187750411646358467308438373135025085650102432331826381033,1393956766192847482679684316559761602953528,51427633054701755657094900914537891595415544903755530968678715,112926832149211786856660010577997924562058211247068154830795853781989182651921693807132986772315259199,1222348912206574820505749884121286899787423321908246620597636607524868242129448484711823229252,1897311298298370013869867856204556405877372633878985165021646979364439437928382789,51426725787409643607726643517821846920283948753326109669376341,28272963785681985474891733602796103432871930202650366416855135555741991261,3451291182376965515830750224572286292093312302212417766565842642714975,6277676487720903706257658311759500071152407517957398118761,603951599262670027113901531909420581947714548304493914561586545002,421299991999890700417128399163469253481333023936629567515660304751,2535592586705766442863904211312,3451223704437016584512847286167688813637611558467570164317154215641457,305893801810869579735679349,2812709790360982595735640228216,6277841114919131473761406373444464494172266492932488348120,160191284624064434127591094443447992796,51427755732175102862513775923929603786389083405588918290006493,2416730997464690779610332053987,51426725787409643429271679274330097847274684472890402901246437,421298182992967727247896695565681873704201027005793820260040622569,51428221640746694674331250813405860789052720837157247012225519,421299990798264525456603372138680568767823912097312419276724814335]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 3958527308346612917656552596307543693298052953631969232022666993389385402346144309071165476968770333890813894573018874964027069216886603835151652222091283971788356047138108920560758862686362696640621093859277396115808896048501633670752599565079655767604579779872905343065476613634283253645275853418921427155952243537448018542421100318243364992192835321738332798938390304305675529503630596487288954215598386696990253577856590098398175997621148815195007107619020855492166009312208713653523491937301751243219286027149334365948050233607492503819817631703968689704492567872129030352144402227439113550210164271775003514069673921195358638042813841162577099852808265162051090780752779384301253471195218110267955380479003697020804432471293627453884887948866009421155125165773138586919227163551901632075021325073211887116735981614735171144019990139711240223906809808531507535175528336690686413208034400600110829443593441656300815244259507203275547850625103230095667402521836119996762964619325572016861110316154804261028998135752981898264508914668588402064643508658098810027306031044571912898892613238892252834788610841477245149663722648369250032414802132777612052147431035864380124511863186890163375094203725810789833224275620531771377501513279726637986796982341036303598943134116278988764305800384084979185692428833026440632677454763170179207331983442293865387632271520332174973980694883105967251717573388670087912790035579755981954169145910691295204425830141489649047849825985250179260945177136928715277873230437333039066160276773034333355712000320517975911109489679735625671206559031556036327799407353995228300915230016891816675093113839709315039895070608215283558308023973861479551911778298214906246455175463853714455037257634194296368974622796345641686180105638225616377426692291674156726403429838090047906431072501626050676827086624403427911348484914490025434858360278436598030445569117865064558290219329261964892584762234800878120759024610521143506886777748330165231084603206953741705461032492955567567295208559008342610715899876253301262709994416454597020751866385710649771775694179872401481560976385319012394969862858940011368099869053589528400556519964017905878632235242183780065478306692194967797264388604758394882254515171720165345891600773922000983548058574695985883002912554582123646622619941534717674319744831808185902311353461437248818556572361296323864048731264479059197481970966006463345491810868828870022129371513577837389783623046239826620763688014574884986767588844263843626679411289402923989655146192853204571165281810461513807160017571904169537728154094322257591523652977374726036864825581637505665276592321157481473954904003365230257540035825481010133441124249229191757500846661258179163646968001425607386983182291774344397451748572095096260372203297224367552972860694160791006704504633197339268738783837057191162732099378835979086937409892109356245395773564578592191178770461347897653820117087952543458575845769054766120801279878106116855831601389021963148351665)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3451289524619382992540494690739249194586124427220943253576497656414792,421297581494687717864379716175070345040594211273040255416060002891,28272963846572283597995211668109304646157042863711330944220877848021221966,421299991901787040558885482715123194571414012604036220897125646927,5709682305021128614982271691762444252172272208,28272141490852385966030774358250451087126157487079143128577061017397150291,2525695108216388159634749997654,421299992073414559014245357078579091851094443776199498738812502618,231611125979634685638651062589104950681613021838398043449154958313281314275932,34805427035030336991898036299481693,12683686115412136878762672499179616677265411581285577659082526851710390239186083589584047347516002,19489294636437643112674722120851330954272311522704108759487735987720840932879003206256,22828256794950614953317547273204248087291071055803950367144869676747158509742711554674,1897366487313238473497189528802716798994176858196573850099431353460232950303867523,37635411622863194145416,2535609513881012503499825988233,28272990826266009135198108414624815910073905648599704772356114860905251471,28272141490852385966030774357982760461023289173663620909087148546946384529,231611126074025770993189602912200944518179912133818148267583664551422589846163,51428270737476877543889839543565772190127544122319461640225428,28272640312401330066054096230530034662156001203002430569289406638979990168,295013469470373315278422682,1897355630921327616377879256819027913554726469089965858860623702501331797229355683,231611126141432219679295478242109094693700998937125625311139345241778739397287,167502200899823163720375942702526022312,308310325320554326405726889,307104349664727064778850988,231609137777885011486756966733179132372933283428437455273497935609516497224365,51428000853633755767565514595420150568425942171602247794737846,421295371660634732789851957168284392553938729927857100054363816631,2535592586705766480247299556024,421297581396596030627549814492070436395322359660873256376747344569,421297581494720652073472169771984682827510229299545546707872694971,231610794790201124242658813844516002329186198650080563605225773188916865581760,28272802080309860632244918616107714547183892792593573168617717506614674115,309522645683349901532938948,231612340848785964010397303467942427092737539629833128031161729428536326800072,231605383093062745833724103540595219787837317603325941713574982225989564777161,17526121473371511968435389931471563,421295371660634732424476547835558663003017521748786345140380680911,15416493386689754228425211498808017,2525681805752205270285135594195,2693845784153945568554172957397,28272963882775191713437318804588101056186081962995744220485396677375476442,275667556979220712499299035,421291956108028264362950234523598251530121413294740734755696722652,421298182992964734823338927366568361478318388084752800834026128094,6277820162831658697935176919719186525520062025489368138464,264786191116534402437989092,355559865055425014721827039469121059205335566878267656444441708359210836607719,421295170842344217147440759043412264219648091654162889635737289448,2816295215634622935447080079535789544753639883494236408843670769199097341216211694,459410703171459715525690098,421295974360406203950287044272652269017156319280015364009579430643,51427633054703948043447941879494836785275398181367639727588087,28272357186880970224662845573405794425378109995317723849243380563665928955,26861594224124881781501,473915451301185078440510206,231605383093062745833724103542787739885452466898725833132036875090694945817343,28272963854800810671851019061243321173633196164135843865201787520496354050,11151712112845665367448994356736367393067909895,84416120086082913803378940003683943177,15543241085457471937942909207828190845166567181566492091385189038205113738296969577239,28272802091830602171446791554455343587788590505671838351725175348231324440,3763492480381408793662777606938,3451189147836927518669975936949714415511859994038741650471811650863899,3451289535065804449163076117508268476782886961694909635460493824934687,2416744297419774144188091253536,51427240735843293989530827624086765780579239374510124671353633,291384920799777601788953378,231605383120024343027653034973319646326371744871358659154506006301026615739171,28272802091823169249221727657727100546295847792443201532608449925308400421,28272963881132700679879574548428490881291044601152275867212300573591126822,231605383093062745833724103540595264389327714096555806277056516035696831054631,3451189146832566703119790780806186438620041247147811744582857135145768,3070196483124643542324197966637,23319278725499609596721,1043083781324677040306080316361589874264939629829011784430324653971546254266648103972550656818,85080734083962077393206224299293131573,2371653595282706454874643979782445098721919437857966985353723864639220455238976333,51426725787409643295467208083389856919728530947694338820195150,8564509849893042432369527083070680216254628691,264782796915679820830589781,12683808351499652979294170542812902563333964463986181752808696252234957015017396310824124387607392,231608033781557192926178341020419121185455415611985277655000147884353793213320,421297379523927638454238088056990244601834405084549072405505426371,51426725787409643295467208083389995569012930910285127522108356,291385510302859846329779141,231610794641891793468979511025753063175089669883839429299020625384477851304903,3451189146832566700122615807417103374598107971170345914243898380567549,28272990745627648264715978449539823523347493752833932830756186016915047423]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 428813475659574923171688656356581066130622011497970506818459350857868936106459656012615785015413031719901845627861420623756938293267732417570419164330342760725986690250079963092507125579647320002727961236292649387744350612682799870149480143116849885099490530492841165403196750122977043237874885498179319159892693974357918988210424535537806257952392773360626356718688951533575648047783491332352850169431699808359019845839305300941967771230636007279033096311785852755394397929979415659496454580947629324727996292304791402204736991082513064975421314900057923621168431844762797096686431339498729638414446499580797111359906530404716313799417427024781179903179854050348059903885396184559543306694451117259139077076284921543747265774003271031185622497157037068150642396971233117596299955208309964814528785284270639087628768374577700368136231839467020398470136918506597903150003368252187960051798298034030669949714786049394217934434422937178881301954726539349404130143949963948031624357777319236475878623481181535993907023527235852346874706482069895376647403886312466545088822315680026518104502572228491675455858536889468791440073761094358198619278176586595907927126986811626460319453725227807926931425165741303821439428174858454267741677796671443318873106397233058358106550221430168550668039341680835741056576306651717017748100269370978698841919118658299468900753330759388461232553245382039703960181626283494062211884324145133206778378071151093832656064582560279428582204425358528931928871732712876464520842817067255888287604567229291727189041925892641569245612103265696751865334105686918577485840960226383624645497736343057103689754319350037789682745336624733876522446905124966402163434742602595570903252543093775384653933578754828624987093237487058955143713661531313416997388384135946081376159901443352642200485049305334890218333503140644828577266797163258692483670151644027215442253832145710959519189845359468762515708867408779084901627014558542703281382022469251343659498722872182708149295999814507376702754168095971262922505321305447997841934428055119788204788010488772171434590926326694695577019194896043535721961864084490291851978754978441933013207302778159359469268821892172375254573524136880322399834424515459521721716964958999040860509742296106883159797650311971788261973332588306167534793413359795428811018078588014276683069014520429663886726840621017976215653408291120745253248140056028882406170393373559970021655409233276602918093671238334896470787505012007425326658076928631922109615260777798600743125889274620810330563629553258680932956594728767764705058635291275554046499045799519505736965430637378173669604393240055905649749325661367691442759390210850268873980922082925540561905184431796183072700043598475025532863223329086075260008871891937711215073284188286588263211750312700072592129836986436855083874732739393716447758189976138036225233086151407954729646897437687867056596410958900560418357690022641434167718459084878220771951379406491527453840515319230824667185444615923623894636299763648671537849074152923078151942976837626252204506540932245692591318167007311716627592447591078063386981040678818743686659434082079868377801914724875035363835396023384689424993920218483108760274898)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15543241057408663749968361561336609930221085847660732965160898325156765963066805240943,51426725787409643117061246493197651459067888340192973932119301,2638438566566105259276475046541489541859672658238315637602126180224307289530483982,421287737650459802626436909261569489756945891662860804588852659476,421296777829467248118815873364861500079123956895805047716361192725,421294366932002286556318125747051939647121234833317854428355544342,421291152957795139286959025996043176517644935116710570002320639255,3451292827882430173174765441931956862274651893394843800444948515308824,3451264850086228344178464705676457305136859231865818573972186661307673,28272761658493222031276374389146651168754115464976494552100181748153763098,3451264850890285844595652344769047956565866251853429666686501582193947,3451261559077113701766380395738092190435849266394087306812459964089628,3451264850890285892489791795550115023974641422530888876212503450666269,421296777829428333445424744472969681811962035401300943082642916638,421287737650459803357678344321388623033376011370404950896488138015,421300393685227202712087034672848955968455217201208839689001157920,421300393685355912046075670792199226435151189660266979045057414433,421300393685343939424662656035493301849001577869769957645665355043,421295974409556811659864634391517981883530260413089936626171168036,51428221532989448158367507862521223281370540810555116886082853,421299991901787031058678819699150149396466247547973349337885230374,421297179612979255500702176878795854168010597292022666463829476647,421287737650459803357946024044499748297569984969888043557914068264,421297179711058970116119063813730063905630385043621970283580015913,421295974360433146002265087627109404911673084003811134920551482666,421291152859715424671542139061108966780025147365111266182570100011,421294366931990313934905110990346015060971623042820833028963484972,421294366931963371882926996855162068580469767274297439407741781293,421297179760221550447109636022194476948061445483231250849815512366,421297179760098827423827518170232910244471109747409060010038052143,421287737650459803357945953263772937711584893925160420847664416049,421287737650459803357678344321390570233886465305888640509592651058,28272923421464837166442653327839063628734862946195840564858928247767745843,28272869501570699396140934498671096830355862150544072726242199010964063540,231610131629363886845975127529792846040281684288398614594674894486194464146741,3451292823463252468754771414050936997645570579268086343983098619675958,3451243450491655396130505222327799000529947756991003228876963866133816,421287737650459800434229054755612174173079151886668988752719693114,231611126074020827046546398312266193414614928500027983300693330051154737808699,231607812642581491184837809656712529997118564990359595990870983030201979422012,1263255766827695813455123735332400299164989,252573766086606163349544996113931486526,3451289536270713680355748385924728118555399219862036648447222827894079,3451243456116404462610854298124892500269749471241071648475556650861888,127329077423454669488975825378880828931773416752028026764574672003987331890220114956436801,3451292826476506420210991434241180039859536156170651959181110699541826,1897352916381129204372402090029772780781955704899735577119613160382210047208244547,231612340781382801913566241249483861194647112287268086189491359111863744775492,421296777559709118253028305401900605033507619084402857578328933701,421299991901754106349793029118208856784554815124106540489557067078,3451289532052427754387745052839055459615172178094961195836420414948679,1897352917044236070700198054045882664038992280413217424593471048332912063727715656,28272990846012064387025905735897814413875997753952602086422631638308406602,1897366487313130566243628774458184004107755921036063021911103616708362970791331147,28272262827068036956490481351012361516197708465430852983501507667350701388,28272761651909797338854033222924854480349894274504099319008562915130131789,28272842530105097800583987211813011940057677882475788796804518836180010318,231610242596561967725184356738114426919465655932980641955398089203857295852879,167501714102182008230728296583543571792,28272586389217187517387627185528350099068692264218128721817176701529933137,231611126074020832269560953727867343481620309793755850258260206924304871245138,421296777829506159138408171324155754984110195214920367264385385812,421295973992607274142473718266648982501082115211517974685514909013,231612340754419567250726660747374000064300906541593748697524287321044228687190,231611346875987328849132849431991628129174848397412677747837373177588827997527,15543241085456478046024114651205963931004574027788147105287726783625353994855183730008,3451289535065117828303044011720516812460576788819378005894849199261017,3451250036728562958708406426918739452485457171223848544391791188559194,28272963881132700164955077006576664078560436010625819220004573260964349275,28272680767131876659130738129305450732752357335949411737283062381612549468,28272990799931307476011633993578270330119675251275920741590512505564611933,231609027646524269744335665432116876560702002885608405522827275239452337685854,3451254969023556644572800307112070918753690008810519158201989955765599,3451264850086154784392503143011256104479556017025004874494321848403300,421295974360472057021857385586403659816659322322926454468575675750,231611126074020833876597104643525013981094382834225666410008564376369886053737,28272963881132700287476896775161539497736770168993244554990044283671594347,231612120114239082563625285617378977308988074336294248252511621488372618282349,51428270572846755866827310879676607671698103525199523317990785,1897363773656935455491417965497569887744599327252286382671037072718172045301433733,285340734711847585269073286,231611125979646208992077578613304055800299912314972802731075314852885569652107,28272640305819311934878918596324194072145472181953767197305706221426099599,28272990846014073476467910728714797851547095102275945657665146273452180881,51428270755432886214116949686625092564675415913248447368447379,421300393317428272904273621554559737692115023695698113765479204246,51428270572846755866881758052469578102957415656199344299623832,3451254976456527849631628964641571160105635954389841646124729348572609,1043089252608481920418464085497430881240524461307575095098558785884943000506247016875897570774,113745582675873988751262183867904719432117266358162956610789555937748889715636007779269226085800134127,12683580189545192633626269481461574656626948012969569213358192288853847171475795215504211241256432,31403709492868804784598014886281517894550441891355326845105935477596282828192653251328356815908526003778215479466143376786943]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 454740716369537053655160989448342458258469554812503819512160216411135890126426602385067108957564108781413525536886247861022225341362048320963161237162431739807928422630544213516567910094306637188892383926900532698955761207355734082037976448772629538189207289612503689372589090200272393598072476646811390120895254468159343177446091566332411755006051011284514984288280092862555862874875122192593432337477467751679072251839105661173963001553814135185110887427868781375714048019630846351971799769787676833819919661075000733444323475628072459021055201736302692945644958928366782468384640538295469345561079162239653020204772891241207809103899776370859388776215065988495003384332026420318738353714016649617383004608596562343101845318833427860261219418686000040646889434684968178124910861874000943191634123443884109776300462142277186653407280157413648924253770219030570502413239717363879086062865706877772861288289896781539124211871324648371696328616346552054207330495239745347493764221934745966406796562298632393927594785196898083322131190683144895525192634245337719741041712952074613960415306030991120529589049707086594804180939298394545478860301821787223814679993584282355503947687280286675899105492203757447800668787236338377963772307530315699056527079891604543472159352562235517614239115033104756091381075814090910990088575948265934118093078818547657457015291336223019485846057984748013538855930314895575601328474495748142624408858464457751488480092264671867856483667498652086625500045185285338977692389735211944476996175775087782323160339041046702120953027872709105502328506971368347590301878124397515598837501689258285349122889446725262665935979065098291114858293584823285230834514648344135098678567908902943593610890012629439764307821568583713683345666311206481061487603291669685508734182294354698466676238895606860791093724422830946015794463396090970764659766394730345927749182388806472982849053054795904410719423234671262181450924538426796436062876035959129090119085166355240421646310529436043492980461046919059694322468117226258052220184347613798120853441448968286082200682260626159005017159406555358661274634531754221141683426366290492124043173641431604022045885475824586143443450849610844444831007594796949548580528246324077600393843492752991663362758068203481506975639578844592112756840671481751717703652080423235117523764661375163533175229008203259226528729726003421966794970304595366110887128766726123913603162983808375127570532857080394994207181715765775788499349079678294215336640066301697746905923606513552805796928234144011769068524797931134516838960512603722675355011382222654943281741354658364818818513910490027447859453911971722365192849935051714841219964318513377407103369902442106095952265798323143832132564709265543096992063011106841555009338056279013003774005312206230432895112207033579868988735100898278837303840897340961829832201640367534224894353554860685395670091710728984611469763846895705332735355258382710086969486163328319274507031068546813146213028226225890649250155832179881193059575039588547847634743376692473316884314967693140440899208456830474453335251096634553704671300746656642118399605942668283467758215788183408152565)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1897363773657043290340969975501611390110247911265710642958071788322876729295029831,6277865060161957503274818222616763717753260535731272468065,51428270572848217413185911572812148682878708904669877992605294,421299991680996924233667981599663997759410566970352938315171153809,421300394028506205327592410433525893910184870968597032886820849604,231612120127696017829061836962237429193946476412529852115342124104281041586117,12750704599037245031889268280114926041783133156714803408583923789842495809107573671677365517731813,1531978384312977623835781989556731676811675882953930965381472927712468097605990920188194637823]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 867767113234486334670423391398958903206989774339127682134733055616811139881080539284058086403803011042382341321753769559745956532428203395555632068919532624057877517594046705219430735357643964027581663676115999164544506282960671694629515314894127843158502760525564559682826902104048622418740384197055808942818091416965180035400029560462540715917271318445277910746092253726527737135508053780428335364204654828022690861926120179649150309879318237750208720781658155373713889298945361659868969338368441306139279125646756637532587043660427428668564751413643527190756852662103764493088142954436804838364690479572474678850451846831370971814489212915032368183346014552611186286169253469461962171395752594785047462808863178113191236898265051629577990692562164909948498641576280676796142960981769061954228623109289977125817254928568788372245957606439202637240593760614000254870912945920435198081225491171706599114516470723159213099379075904674392017847384843639843253771790877651163201371525889454641320877342688463240937379079794895029682164135010907416760600737373145472914275527001060115181781907170298770847522773659287017027239540817368740913166817317863666345794027829147386835341490705651641686969682946854644237794780571373103892944552587741775541860890734557171122014648528670594345562929592721146890983019084109255726389977830552158556947406088294608154615520745868704657877225016450059996766320236340606656475742425850966737068413860324917473983475956309831784726335652166360565248606335395750494030019684023669026108545730970410010945659015899228648947402256999586561780268786929135714725327527169425866577029459830838051445305781478823780240005948788852683313460195081636697402735151611467069187824996115007396954427980668972823454157153006775328596752212142574701445222949012257058158522557479544532652602795221024903055197154692174828557068445223004399387095352656486981698657926689263566209805832878950118881799874512273037544819823425216682345224488978942522898092479636343121116537684778680266674343066881957340688494877966426109855036094939957088814882698718114494581091852414796138872167340633564801099721866083955993997732199610586294638415335253432903449899374388415634902308589046734546729984409391370078088313317329658169982326662822787340512579535663906114940858324124844732147072276057214956064179175684306683515026094181535703515806300465283269663384743362736291080834662390762450915504813207015200994713872945317743893977192549022161585873604122068601082314078643375085435593185186841273833745065427261896857349804921860586494341479736248326042733627839075206556637703174356849444213635258396356592629046025155658095743730788707924662023771067988241249869524330061962117901711716038639900341255460763598483365242346326743879247540328065092230982832656418358056)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [421295170499065215993481725551869259594325510961611253187854911537,295011108070923909943052374,12683686115412136878762672499179616677265411614213209548218552983700358690174325715274491711375465,231611126074025770993238678693584273964573834414811067535875158101068354603206,421296577035843337435072184361036162531220602309414144368398223566,295012731618624760841423055,1556484491577639883783726504516607980142288184735741191024045891716918854738771399206476105947,231605383093062745833724115518698066829308398723696296875604879233936763308361,6277676489182450064858351447379863934959673239212764613096,421300192572772385261306646078659092839084008637051376234969090542,6899562864960541758765742757347094896192054482949650411513699473970901483465316324624740676023819086899104255]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 4063735080798956374005804513063261940413713434180225299480035050671488902070089981520124543681056985086655387783474018841718736174116197660824368238383084984482212542301859687521148335363137255157764354727198186559900674524927498555465978849356596935538623093572113556198425787367900727474818672777880315788503986848011495563674872918240154392274019659901006426127061435640457782068847930813933822425263104470817001146946875310584124354972987156288648615065065721631311351660087629621878845870535419364966343554338381861308770841733710622899561738387088234010437365391357043066112561191445297156768318104841177626535474606514894299887872555321401467255034725924525498082838038718838881094349417544669500020037550953498637542265662321699506172208282573584551423395041110283896545019455892750805747213152609444367818248218610106590064513004068106910724304791828822194698036033182535363070946453666213061148206300665840161474232082549649606463542248038592974910833101617356946331315081903454478926695690444586690410031885789401435155882294659228431072411259042423946132833639438717610444768354550169628461150359349880526554498747035028147978119696265286096581348758843645636109215000164783386710685571558567489865040735878573238371561754324011072334895206282174515837738033836234712123884729513796429322567273972345665056302284828207342680802826279686733421929166838647332655974417367663957308661250725156546304839917477590099059362896841629803972129053774504978425569165136734543457344985313102004212243991782371079702291408680219408571292137333447645638719304119628674561112245652065318892791112006751475262152989753803987078239132112066952449200953573127574998154629953025158727279447190239950007958845323846325773563093809113930294736571208008106012159140872278735070756709299476503491544501611707399183708913218180234380692130328689865501913118998682488192141597973896338643896496209351357345101986801858790700113084496310460169242743378933592179572931610871760314767397048130007811800281152940368953101168676361396275403751671447930886949841226237792431948041269420645794372716617888396714996410890239288749583861487047095485496813684468878808194054090385424646397210408474328203951992966204232671925930765681987572828604681460134436015493175608304408456242446454516140697748565666378337011939986731048107609323897382738829674098216036983778980771272471737788164734757859650495745767604909735278731681796409207239583779886842731476182111081780086313357333676934269542253377438866165657296682598882327156192435393453750530008174528146308616179727166894498240742682210638601981961433075078765076472674723225383781826492217824784499356981340729708050817367762446424426482187774426959279639390366257915199445948220682336839631063877571295388162934829561607163375932320189211070286775484733633644518336863947799138928253)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [766317930808404548932904229416480360646130080508988117,2786652440789869989418645907373565440343148322241693110518545333998325127892093654,51427608534773101802824164523953841246937178647608737345227479,231611125979639626371172967406052519930136685555406874522801148777604653697753,499305107032317927720143581,3451231931959876750329019579044643302351773158723399330896311615408870,6277676487720903722591211924241912587073265976816260008680,3451243456116772261540662111429118437582294699092821361712345088183022,5709671412661667801437751461716731398862981874,421299991313197995156605474259112170345178779259997058819072903923,5298050807832751179447752545533255858086698638105089007122050878196468,3723869935610359491758892272373,1157163760963871265745159622092185994919542944290468248169466764083102862423858047450727664376,4248712981639218249496684776186,1897311298298370013869867856222518992286146086610864080123778377379751628917328635,573444381025764588442209743413784988307127150643155183175558897377643215300014503719815711898041876138768,1747841783264321421949633251660514817952530,231610242057302144485881084073802064963495046267219256442343472932260548627219,28272586395800411170914935400986043013726869756501693533762608701721463574,23041728536384761556603573106821912,231612119332306825010313129564591331348440587168065275520127247127413861042997,28272141490852385966030776550904358606683635319327155932732113245780757302,1043087756996231460143500675538461181330271953124111337987381628021595485520870474782633544532,51426725787409643027841912871331941806139813574796742799313784,28272721146160976758261159999238756711486087382250807796558680189274344313,231612120033339495502977552695713172757923587788058718493409897879325257943933,3451276360582801820253541154041274154067307555817633245031823160822656,3451274715078367101686115652844880190688408269756555712661059701492610,28272640309110522333615650169940388214129320744121422302958070832944827267,6277784244967419653665059145960743734777669034437065493381,28272734691963934343896149334015446920735696452596171178581289893064788887,421299991705579711342460601205973863442492291536828713004446960537,766317930629993128205280555634704598529346617085971355,231611126074025770992772728202105437259365858814616975822075676701877462813599,23041411575373391781799358620027809,3723874771756359779454902061987,421287737773062441244071952952518557770645166205038994752791301028,3070237586602510439711037311910,10142403264407829938674408676051880,51428246052921390436010853431203136843809540641644189821356969,6277676487720903689922108260857741583311484755069526526890,51427608534773101802824164523710244315453321918391054351911851,51427510455058486385937229589500467081584313186918437829397420,6277676489182450064858351447379807114413097619529743125421,6277676487720903755258319148374638809878350957343010638766,6277676487720903787925426373002676450155492350520598645679,51426725787409643830685092845852518828952070422442662624676784,6277676487720903689922110127611975867434114437479886932913,3451289533056739598926119163948186020534789607727529872382935910239154,6277772272346006638908353221374531257811498320209583721395,6277772272346006638908353221374531257811498320209583721396,51427510455058486385937229589500160063991794491373883057163189,51427216215914640135276424786871135379977286992509387039230902,6277736354481767594638235447616105393063633666076731952055,6277676487720903787925426372784731303100219097725216410552,28272141504017829255593761012175146756909072146993112227967366847947262905,51426725787409643875286583242913765112023506931710588617673658,6277676487720903689922108585930900842113983137760949488571,6277856080695897742205294693477578540344977470004522830780,6277736354481767594638235447616105393063633666076731952061,1897347488737374146724792389787761849592306138309573656936794632102773406401743806,51427633054703582578830167226178405075465764674153820149697515,3451291180569160216039386164571243388158800694755864873970091877649394,7945640171396616373088589281586971212083510364480159050691286115858508064719536203868792453638539608859790335]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 2032827206137476674584125221716976146166295320149920372619658130953271504048390109946996722458026243508386551529578627717334481701653200379807813197936537402830539080578132170641051030108109969313236918579561197649690035204937920972859908257798425327415126805465896150330867681241945237709339816449623226341810383948258298203108553085668675689701759839983223623964661030860914660234540818943188741407860674055671923174657433217929760456295072003764005145430493170599447353669770026623703457359052964149802740954912776533754366386901936908848741222674206995273859699628316546794647793779756176333936031302874748040298233029649400993197163996944852080487762977983942430961226514595469539990188460497887119226068563447573952182374650234562012794733516444062431208249823612793429579519256686313777185591228568486082102892817306435371813399603873848423688568439990116751730360719432770588137062171733073268972716810909938217518541521492181254713538537831930889704119037708545473323992747328804422749054498309008627694915399222844984433375417945729120641212083766260424061377702735561263638030328723005164350986303635584175143806407070427351275217650258535412439043122232179454105678700204773320323996739069288056926948854392403694095824772486624762905163074299851511904551381613379094956587609308452486091811237797788088231308909617693707921456925039101155184980244880132305393505081820751672877445616329273015439092106024703606180838065758349195445148445231229512485748582597203543614499897941679899073726065742856311334341920128054996278076152966385486938712354708980965060193365453704172831537717990848456449552073936238509563597595932559012653272574669316800962659067471480456573830775226830479953777973409385551531782830847533447420716830198312176772808001040650992963195014636112272075994922736584299096038866550518327751523293532267631806602209504419745312609130310666897040224323317115558065379099014851432796688421226596769048666286771291918013388981665252532852620116508999919224350479113547380971330588761750596872890674428586452884579269999619083238908004707066979908102610034738608033898618265200141354159757486595907702640904524800728009458795512947058271491552238831002143115268840366827233154623561188356789417627032595931459643705508716803307139428508097732152861907444903949070810566437906434532323076469919546865327859114231116255501710990042405115624561012674384723095909059124131575617501796738616639767871417985370898077073827306590254981024049029758617175848390573432259820192232733665202610446579367844191928707076552199534855501033406115014487892922025170767176052727628767740913922365065513165651035866496908122807799565531973444893943246938590769325925020232412955799284951427011481892154853688524731428294820378263619063662657420240168175152506694911021602719212408169342870564031841068859778206783940894351326178199380153630472832966372661126523634426112627634866544261276547423654517370775793551554338880320306229111201514422500217889640058019549352238632586308522934189272592598086078439512522053415238725533429359679031450216177373)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [231605383173952464085755316651441398578063694309589654692443678176863830592607,6277676489547825474191077176930728322592168405232736193706,3451189147836927518664495171869122770830264542346165341516210474241346,3451289524619382992540494690739249859199775649318444614389627333037394,28272141499080110232899544447951853767223336534606492797377249317682597240,28272680706241980393173893253248611328017219107832235014045709709201034620,766317930629993126211194856061736033119046939880377771,3070218249840036750417498557868,766317930629993126211194856061736033119046940685684149,51427878253988294199323127285803675965154809040326299348815286,33208084954391314746807,28272842538332620489080370887727801364137073963062170065522526336274320824,28272842526813486304881277942815811519806810415772735474277489609037237689,28272640312401933182796069053797282646813596614331366378738041710279839162,28272963851510605075258622620314240193674141375404494481953829627987152315,1238070617589743128306196073916,3169277632975053047279622999485,231611788776469859106670044810032288769753121931455000365361614361038135676350,42186924860730758435447471821560000296746281166144021545590129204956941759,51428172493133967371708309364332011569600848837656381326544320,51428074530154237608761915941534743514568949938085775564262849,51428074482263751956702889117836398916121787950000177996025282,421287737871157122001898230056278846778364368999111620267713940931,421297179612979255500702073430960277708803136236380510312733789636,421294367275323191885222781667792409829842615134446735353891966405,421297178656672106081211870648478824273016539383702209319630982598,421297179711058970116118960365894487446422923987979814132484328903,421296978525044368165277647349242461726314470832415402163449023944,3451284598953793463762133570489809199657861950318828151672640713444809,3451284598953793373966742222060468453764363985814041282502317306727882,51426725814348407697686064257453099046828649551608238383746507,85080734143388031144791785526519057869,41966945281214443155750155382646747979793740114072314162416700475476725199,28272761651910601445472133777166444607143018628289752101650979298690911696,4314012754481752826942406494895160933128376822949450939388831460150737,6277676487720903689922108260857747628235766795179805035986,51426725787409643027841910874731540422669377149504719191526867,6277676487720903689922108748190177672065252356271417249236,766317930629993126211194856061736033119046940685684181,31585842472060452457947686816790099062024429761869595575413862814760521174,51426725787409643027841910872946619050486650095859231170743767,31585842472060452457947686816789941169012011914365131711187931752678510040,3451189146832566646243991278186565883501940167150430310642175808818649,4314012754481752826942406494895160934426451042419156290881954964360666,31364986588963154416749774629197223358510090545452483902311710780927036891,4314012754481752826942406494895160933128376825367597744553060834659804,526612885068573343132617980333882274601010707955048285163865689565,51428197013060794304145774129212266923350989409014455380921822,3451189146832566646243991188983583757555253866804552281598994024254943,42186924860730758435447471821560000296746280938363054907411999978265955808,231605383093062745833724124499625762070275689902300915770615706469297438903777,4179213021145999627969071419421928555192939509530654092843482906283491,1897311298298370013869868027900934243236684621362860770680840095700380986653986276,526612885068573343132617980333882436860287536873263771562523151845,4314012754481752826942406494895160930532198685539241081145821928279526,1897311298298370013869868027900934243236744493777365490527703809937346847098850791,679644808899445505053030114311050932750877596626415410145859128808,5783329847841462695751758817099595251046314201256688636049280138333673,6277676487720903787925426372784731303100219097725216411114,31364986588963154416749774629197076353204348431476809278208617779984649707,510157839495361282711068288503651603203315105433712828401568042476,51426725802375786284573304233416526424719967857682496030166509,24502190795372727461721052499365358,231605383093062745833724124500356691365712699351810930048205707566065763929596,28272586346428645365934614111171270207649950652149938787724508567530556925,3451289536270615600640767593628460458616110678866105978388489094221311]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 47063594359689260880508186105839998886841084882112133380611105195185670138549380221278564477215738588701464019498577486623626524067098082110060407240108739736005443731071957978273998889025754626992073693078885612519147840149754520711649037674353530069513609173333835419750141019735721096834958041043163908848107416703329520393042791967156570975106207809226190750452580193409382319516944363017266779073311098338614426330273656468114464886539131028980968971087870244761757128038406697432290021660589883884212512154807809133110970509458181881977018808148902574276443475035504577524227062321811532762696726078897497859650143988833142332987771640412554521062630755491826729301713683920118475045855082031016313866135161069157021402560665497320731309438029934879810812248591621418686594390052310457801985553545300553909622658413346323455997354321147411116422432860190598686037220423327327341176242715092406379429406166420546506223241978438804406883872893616530001234977028408908758620984106513740883865666511036819347900958865775754759128866944182425590196189912901531966574289091426467841166228046829998527831697351875003515275382029072984619153586482799070296041674383704323642327754698845920598349538109633363770562758105227837007127206568662119186058691754077099980906755787034431525711247072050026169288008789883907159669677735520016214502618795383592077377165269747906555358716324410993711472479252608092795556729740110114831404790336854836793172913421421139795678120125937517200021347018050124893143940022938979450172662578447388071654956438728398151412463660112609520181462694470754960962806489772105524180478615147373827117022318549368424234903004521307274325720207942428838739033309066594289112593251530395723568396023862511609137431706950134333180918396443190147712350141345702511646024317581651069286237118470750651599266072694741670858479093047615755169944210859790120648061033141880130381571166251007407921590917108831601764422082157499270870665926691510933715311042887286547209493201021915016975239723191273225319207687530776598703833106712219155305957053185201329287322633013678485818628125944141273542070635038375140998367788251863233101838902621510110327536871620436584522817628400525443019599244944135516368929488052993153179580062337050498945492393693801555508442026963382634427549617629244907784288886961896405301662786817498610736501181369089816613278831752754997875526459206982676607745489433082250876655183341780980435766895449783246960558775582083422985123091523117863804105883806095176737732137189634958983034958560445519218396957444790283094553356099066305187562668174771716941046816591501551971607952412629389843872600809258270365783889938378343766464644422157488548953378467029087291106283404345856828043673065712606101487989472818237776865262646804837188751249986089238234956409718320404890613770259781159827104957872975043287809662649324285386611402478409277695632473424569542206300221852980203245824965360908444424113248655957606575008130937506623902631433397924603759529192742770259001664622913258349)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [421299991607437138637480725731189070007116934335724215364341386752,421295169984131748485776833373329702718718226605419664276563348996,3451189146832566703119790290173441899955740677195024812194868843433598,10013547505780440699901126675435037817536229093218334609482745788157335619439667045837894436081373,1531978380609416705618553628771034729112276615898417536658879515254285224583889463183986675422,28272586346427641005101098781309340292072477524806718168620887383913451312,41966069010545560237823762849837781253791295848508619211556927981919063858,127328591608003263717495793868449633357790432714271991252253015805902110156401180637318983,77655945611014993502369199170011443116329291118242022072496337406515514827179044335359749948053180250,127330048728261626011547005216122739356487940205691631030816577034509985866905239161687930,28272586346429448834956741413476749467010579836505751077897800679531925427,3451287879114703068688893392212024450687226287692095674857798247567285,842241364261082150419243946738811136229096583027974799273508455390888038200359500744341206656644180529095,15543218835278412908010594114074740887601613697025714355739787635525390956244667125732,1897343869461589884816226827932338854069877588202523364103354904464234779268370405,15543011324998991150068594840785068404545351618215233835682227803667280167326599532543]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 374352690114747097209376906372767905759884442676676794687023027987682153037914172859831309843230640166795005941594338409614843422891738654848928460203503816254258997448516568131977312422981767151654791889500142948848686285759810571282430137465268106574533576062318570674738328015994356852981165402222516035588895597805053595146695601968940389094825955829943750171160517572814302165517279210662654600152061021560457992742960919942788639154969385245615648928839242968800819916810414618519768790246864410909243633320278449505626609246757242654644710834685086748792628020086566873352642545318149870776829495892976570906594459980734266270609707802589912026200689197480870774596463709201206368803144974082940663575321120554322638082934319755122271116676458469100572261093818414081642233034959754329086460783303123133385058795348268163768807145924178499973279226700334325450564647599672496963925850181566785780244272212447254517234688629474080445496029679881528211590339437350282760324784521305864324661243734177567761818572680534860566435593383030916190250264419070218441793665183582528090198770789539571468852662093436463373314790063622599262878715431556665728085385897234078322617388464925372781544372911470245514716392514599196912741137770519602410078719794018028695757132067279094252469216933664501233916308650690112061391909767559201624661987777494474480583142569444714108591633702147003785606958628955803420548727675789573735865445946836215805005668847009573334039975265041119381534353868516919682223836616765633789114854829141566935803249524424716207494823432860203326456377998008930415669288504794336988809735638760051650584707221130975931904363396978089072572035236095733040209903116790087084027814055816853540487109152667388230903085868543268158656468848868113578050394102529115474227634819426976320131239966749518903100144514260339482703457321161716235004376599087992208621044726645101068966039637192152718259397819651102843715194241764241447210566640376909738258923209114165612191251259157477481374458736830760963575659133284098394798495285710708736005899169591576510227949352878190874530999489046502044965846714669631906659594993905783614206353622215346956795517463162798416803778947532636436242195020566410415409902298699031420464850550137133339179385391282100064624499242414007905555095981367957780527200275981479473110731819985667533268999769033390484991014286949084416500754864908270711416393545959892351750252597955113828669750248958904193681193261676258805740532064170532426746670833836035122995936931204244631827878357144422692854095909319145948541605811482216882972665219532146725956596056180674179273223874858588562106435528080495272886727754274437312884819365035401008390326267640725123238576165451446998996652297541102145645502868280843337870092673881677416815810855788)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [6277676487720903760702837019109711045838920295934323511565,766317930629993126211194856061736033119077728890310945,6277676487720903689922108504801305949869861300734044066117,3451250036728808157994944969141521305880536236108641536370248856293703,51426725787409643027841915530275295590321397135524070712856978,51428197013060794304145774129536815255270500031248622116852157,3451189146832566646243991322788047639607658184875265995694702725091781,28272963846566658432054017935192117222508906247635967104160780665637229022,8544978997786344124113836895288693923427106457883709637417807299358907256166202678755275127575039]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 28902670467139603611779296379773382030264839750069361580332195914710826762612881534867821912352587022778615521371146964728267296044258753946436760231394518337533958643447847703512917725801124988810522443928966501818345101640119482066899068086231418079780013252019218163870092241416053336603457770113070959760753289386711262669608773480575621910081040308562415904696721040666180834665467692297920334067588782799085701253325018277349432890281603915989999373697575805428596135358271158153218409050992324454859404260223480099160622421059361113197120680597692284392810110411775727905396296966230609253414021313859164419529320239321107400049429119377888876653990803341620942467497595544644444190526665209283741381202221892574224072390475482041502363350825218356830185302000653355416293785354340856695815199445917375907133693250371677816375930983114176405577151866011649563128490747726097518798556010427319163789592423641374970570308840688528297381026788200297105762847398083591753035344557391743590206126013901777982231035600576745771786064441414998500159063747742420312201902821590260212735489076516599450398332859898372585580503847388673191303063735895610396639574715832763695134827516688476066837141132939577569011597451450877746250485576164739293862628449143488222660609407365311061260053195588438399007047669818400241145497822958922926453203150647582887018429012311072422473948890956257632785469903493305676329649831404924694065663679626408564863153548239243628959306942021604307599978443099309785790317646273684581099782658311161533437404369436036560665738257169351468578269014504261888512706937318577724395737126576578097876316573765563505908419235283584140696902872144320908822853867756907508249121724644313838259775680770363443862283614051477249130325788190209504991459695064238763247322793962391730278021393015340293198529991309528065812044725953336643021136184856733651667168494278278303685213299760249558645300372482083008354921874674642266949855364560649414024590789343898061649143748382441551040715518173331511964899448135369817285062619103774119115839904351308871517085472609307138233933361192058443091860824943247189750290102649218328798535443998214226269143878326491693835301235613467747189862804516048203347428139726027875066833528822523099845665249815803717924803705188748140215382706323794022869865432515298737994676718976113761418535373410307919665162551613911017581676074032761416044308511246668320718710182990625862829997929160531933547112403940889421701647338452733407304329053407326487704457798506645206520210023724926084095975220219398472685053353173905896991466935525358713961424905728010486316995620431708544167950056566918096654213599653818487154712314715959283358809240230172775415331427305872383606237779684468392100058672732749878839955161855827646)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [93544669266356582789452497077848636855352409641916]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 445 s33 20992 (Replay.Compact.unpack 445 20992 215547597021912714713242898065510205743786931064545481134849125482315082641451025426181933605859912210569134684189365440769557897408922613914595562479281228330508049445572360770980037237837468773447523497570014635010925863680359314441106072722801920692762761374481365261997109036306069990369301288020376949141885975692073253316115365203545879201420215086433836187941763860892135126464653593502938784508535648727117809435814396214495031101160944698132734531026356384424356469942494311255121193779205145982992355435959815674187719712564827472166093449094646933547788945495599523010039864564066913439507009584419937472698186251136100239225698750950141894516146221720308066449066018420114526659847902633416353901497082679367988167219449313255904862756272207771020415196039842388823116492721395907727141600826629760769044602330704976173894393788850686780025335259127048895568351865573435499547594891900850992239014907326300285247461494271035299366965585091371457949817270862549581020661321706836254583170095016751597110359166896140459797257119472367508255208232495304937077075453501649446748547244040535489402142710415134847950746338684669121797209457849022814114622767260675293065799603538382229198244178566297826260254972155327601392503392722789234246654525385556487604725184223593388552677974540662295047856792016219689106285105292725282204638743259802024071895865441254919255973065613094722312285134049030632670463153284046582484790546964839040123756886595269405755138923548174113394043292395861922831316828738726642187948855208410215966794221304233754189206361171857704939868738510134544446526336306629279984306540829673784717519551623558040997880342782685073976333329931244038355996848587443950821225696385071100871427933204939692661603469548854130387686537138707348391130772706386294918912178265803836074116203184721131591152097783980516459881425070878576698481896074040671951311621575171923111923143856008155258107122906462397765860261564110665885047963890987261773826681824783662871281796652930738299566566892702359205528547399896630567283053656967610376525367456033602584348174804464670288649183544771188059207452563233209096701614903477406830920471074192876787556600460765746228374313246572472746309845847614652703885938361893801977343701961885410406534675181945986285737224902113842217369272790445700541914811638359933113966923574678279130804608072713711702067194206565397214999191326248952107611223755424327325989218462087634878822062998480667774118277558034154520399346033770556629)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195429857281717422545784133411738438898732245076928268041453568 := by
  have h := step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))) 21436
  rw [show get s34 21436 = 115792089237316195429857281717422545784133411738438898732245076928268041453568 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have bit2 : assign z 90 = true := by
    have eq : assign z 90 = true ↔ Seen z 25 1 := cell (x:=25) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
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
  have bit9 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 76 = true := by
    have eq : assign z 76 = true ↔ Seen z 11 1 := cell (x:=11) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195429857281717422545784133411738438898732245076928268041453568 : Nat).testBit i → i=29 ∨ i=40 ∨ i=56 ∨ i=58 ∨ i=65 ∨ i=121 ∨ i=153 ∨ i=156 ∨ i=181 ∨ i=182 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195429857281717422545784133411738438898732245076928268041453568 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195429857281717422545784133411738438898732245076928268041453568 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195429857281717422545784133411738438898732245076928268041453568 : Nat).testBit i.val → i.val=29 ∨ i.val=40 ∨ i.val=56 ∨ i.val=58 ∨ i.val=65 ∨ i.val=121 ∨ i.val=153 ∨ i.val=156 ∨ i.val=181 ∨ i.val=182 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
