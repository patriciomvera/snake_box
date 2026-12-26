import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (.fork (leaf 22541129293829) (leaf 22541666164741))) (.fork (.fork (leaf 40133852209157) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699))) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867)))) (.fork (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003))) (.fork (.fork (leaf 111611906973827) (leaf 1155085)) (.fork (leaf 95118293082253) (leaf 112711552868493))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 95118293049477) (.fork (leaf 112711552966797) (leaf 1171471))) (.fork (leaf 25840603766799) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 1187857) (leaf 82209907429028706310520840))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 6493974569610265067656)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928))))) (.fork (.fork (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 82814444134824463330082835))) (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 116008477155459)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))) (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 46732801122323) (leaf 29139004497941))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 46732801122309))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 86321931657363) (leaf 99516071190675)))) (.fork (.fork (leaf 99516339626131) (.fork (leaf 117108525670547) (leaf 117110136283283))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (leaf 1237015)))) (.fork (.fork (leaf 17044108140563) (.fork (leaf 30238650343447) (leaf 47830836387863))) (.fork (.fork (leaf 30238650327059) (leaf 47830836371475)) (.fork (leaf 87421443301523) (leaf 100615582834835))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107194376) (leaf 6789122479188201341064)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787))) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 87421711769747) (.fork (leaf 120407194837147) (leaf 120407060603027))) (.fork (.fork (leaf 120407194820755) (leaf 8043618172539877081226)) (.fork (leaf 1286173) (leaf 86322065875085))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6936696433977169445004) (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732))) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)))) (.fork (.fork (leaf 1302559) (.fork (leaf 52229017165847) (leaf 52228882915351))) (.fork (.fork (leaf 52228882915343) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))))) (.fork (.fork (.fork (leaf 8191210140627843072142) (.fork (leaf 18144022437905) (leaf 88521357631641))) (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 106113677910169)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 106113677910161) (leaf 123705863954577))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893785)) (.fork (leaf 123705863938201) (leaf 106113677893777))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123705863938193) (.fork (leaf 123708011454621) (leaf 123708011454617))) (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 23641983311875)))) (.fork (.fork (leaf 23642117529603) (.fork (leaf 91820295217283) (leaf 94019452690563))) (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))))) (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 99517413499043) (leaf 125905692565667)))) (.fork (.fork (leaf 125906229436579) (.fork (leaf 99517413499013) (leaf 125906229502117))) (.fork (.fork (leaf 125905692565637) (leaf 125906229436549)) (.fork (leaf 8412490009117514285188) (leaf 1368103))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (leaf 127005875364007) (.fork (leaf 8486285992611741450374) (leaf 31338833174565)))) (.fork (.fork (leaf 57728185999399) (.fork (leaf 57728185999397) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747488291) (.fork (leaf 58827831894059) (leaf 90068884478223274941366282))) (.fork (.fork (leaf 96218878664867) (leaf 129204361732267)) (.fork (leaf 129204227498147) (leaf 8633913991695749628042)))) (.fork (.fork (leaf 95119232770189) (.fork (leaf 130304007577765) (leaf 130304007577741))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (leaf 6936768500368374268044))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132))) (.fork (leaf 8707709976289488437388) (.fork (leaf 1433647) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131403384938639))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 62125695688721))) (.fork (leaf 62125695639569) (.fork (leaf 106114751783085) (leaf 97318524526737)))) (.fork (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 1466419))) (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225878470707) (.fork (leaf 63225610002451) (leaf 63225878437907))) (.fork (leaf 133602945179827) (.fork (leaf 133602810945699) (leaf 133602810945683)))) (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 1482805))) (.fork (.fork (leaf 33538661834789) (leaf 33538661720085)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)))) (.fork (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))) (.fork (.fork (leaf 1499191) (leaf 93696104730989123407855638)) (.fork (leaf 101717107957927) (leaf 101717107957911))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 101717107859607) (.fork (leaf 135802102669479) (leaf 105015642742935))) (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (.fork (leaf 1515577) (leaf 31339772813337)) (.fork (leaf 31339638497305) (leaf 66524279119913))))) (.fork (.fork (.fork (leaf 66524279119897) (.fork (leaf 66524279021593) (leaf 106115288719541))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 106115288719513)))) (.fork (.fork (leaf 136902151184567) (.fork (leaf 136901614297241) (leaf 106115288703129))) (.fork (.fork (leaf 136902151184565) (leaf 33539064422427)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94905178115550791936065562) (.fork (leaf 94905178124557991190806554) (leaf 1548349))) (.fork (leaf 68723570860085) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 103915996946589) (leaf 139100905971869))) (.fork (.fork (leaf 139100905906333) (leaf 1564735)) (.fork (leaf 69823216705591) (leaf 34638576082975))))) (.fork (.fork (.fork (leaf 69823216705583) (.fork (leaf 69823216705567) (leaf 69823216672799))) (.fork (.fork (leaf 69823216607263) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 7121298999747529801888) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 46734143692805))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125908377215173) (leaf 125908377247941)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268))) (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 6912811079) (leaf 4899528711))))) (.fork (.fork (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134))) (.fork (leaf 13893181639) (.fork (leaf 15503794375) (leaf 13490512007)))) (.fork (.fork (leaf 14430036103) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 48933703852103) (leaf 99135754527527676485861384)) (.fork (leaf 119310502125765) (leaf 128106595147973))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 114912455614601) (leaf 119310502125705))) (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 44535388921925) (leaf 51132727140427))) (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 130305886871749) (leaf 130305886871693)))) (.fork (.fork (leaf 44535523139655) (.fork (leaf 52232104534087) (leaf 61028197556295))) (.fork (.fork (leaf 114912858300615) (leaf 131405532717255)) (.fork (leaf 113813078204559) (leaf 1712209))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 62128917192777) (.fork (leaf 62127843385361) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 8855378520966094717072) (leaf 63228026200147)))) (.fork (.fork (leaf 63227623530515) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361344659) (leaf 1744981)) (.fork (leaf 51132995625029) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (leaf 119311307415701) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348))) (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526426882073) (leaf 53332287332377))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 53332287234073) (.fork (leaf 66526426767385) (leaf 123709622509781)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026649)) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 9150562459341049888920) (leaf 1794139))) (.fork (.fork (leaf 52233044189259) (leaf 51133398212635)) (.fork (leaf 52232909840411) (leaf 121510733373595)))) (.fork (.fork (leaf 122610245001371) (.fork (leaf 120410684874907) (leaf 138003407790235))) (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 68725718605909) (leaf 68725987057749))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 123709890977949))) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928797)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825364451359) (leaf 69825364418591))))) (.fork (.fork (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195679) (leaf 123710025162911))) (.fork (leaf 140202699612319) (.fork (leaf 1843297) (leaf 141302345490649)))) (.fork (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 8302034753247350751392))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 63228697403427) (leaf 133606435234019))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 1908841))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66527500738601))) (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (leaf 66527500509225))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835916005) (.fork (leaf 9150666052579047833768) (leaf 61030211084363))) (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)))) (.fork (.fork (leaf 131407546245323) (.fork (leaf 130307900334283) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 9224444023324234498218)) (.fork (leaf 1941613) (leaf 62129722712165))))) (.fork (.fork (.fork (leaf 68727060930667) (.fork (leaf 68727060930661) (leaf 68727060930637))) (.fork (leaf 68726792429645) (.fork (leaf 139104127639781) (leaf 130307900350637)))) (.fork (.fork (leaf 139104127639725) (.fork (leaf 139104127590573) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 62129856929839))) (.fork (leaf 69826572574823) (.fork (leaf 69826572574767) (leaf 9372026984762366017742)))) (.fork (.fork (leaf 9372026984762097385646) (.fork (leaf 1974385) (leaf 62129856946225))) (.fork (.fork (leaf 70926084202545) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419347121))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 7852679267)))) (.fork (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))) (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))) (.fork (leaf 7718199347) (.fork (leaf 16577896691) (leaf 16846332147)))) (.fork (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243))))) (.fork (.fork (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (leaf 64329148571701))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 64329148440629) (.fork (leaf 136905641320677) (leaf 136905641320629))) (.fork (leaf 139104664576229) (.fork (leaf 139104664576213) (leaf 139104664576181)))) (.fork (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589))) (.fork (.fork (leaf 9298276040562678857908) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 69826975260727)) (.fork (leaf 136905775538359) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 9187586568371679461560))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068411) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696187) (.fork (leaf 67627683504187) (leaf 67627683373115))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229403)) (.fork (leaf 140204578857179) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68726792364093) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 9335178535360133824700) (leaf 2089087)))) (.fork (.fork (leaf 115457138711704186634747998) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 9408965512754617893054) (leaf 2105473))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023808625))) (.fork (leaf 70926889590897) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956250849) (leaf 141303956250817))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3408145))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457297) (.fork (leaf 3522833) (leaf 3358995))) (.fork (leaf 3424531) (.fork (leaf 3178773) (leaf 3490073)))) (.fork (.fork (leaf 3522841) (.fork (leaf 3277083) (leaf 3211559))) (.fork (.fork (leaf 3408169) (leaf 3424553)) (.fork (leaf 3457321) (leaf 3522857))))) (.fork (.fork (.fork (leaf 3244331) (.fork (leaf 3326251) (leaf 3408175))) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717))) (.fork (.fork (leaf 3506485) (leaf 3522869)) (.fork (leaf 3408183) (leaf 3522871))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3359035) (.fork (leaf 3391803) (leaf 3440955))) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3547567)))) (.fork (.fork (leaf 3227973) (.fork (leaf 3211591) (leaf 3227975))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))))) (.fork (.fork (.fork (leaf 3342667) (.fork (leaf 3391829) (leaf 3490133))) (.fork (.fork (leaf 3539285) (leaf 3178845)) (.fork (leaf 3211615) (leaf 3277151)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3391851) (leaf 3457387))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3506545)))) (.fork (.fork (leaf 3539313) (.fork (leaf 3252619) (leaf 3375481))) (.fork (.fork (leaf 3408249) (leaf 3424633)) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3219847))) (.fork (leaf 3375485) (.fork (leaf 3391869) (leaf 3416479)))) (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))) (.fork (leaf 67) (.fork (leaf 195) (leaf 1105931)))) (.fork (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 10200743943))) (.fork (.fork (leaf 10201653272) (leaf 10603446279)) (.fork (leaf 10604306462) (leaf 11543085063))))) (.fork (.fork (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12482723847) (leaf 12483354682)))) (.fork (.fork (leaf 1695879) (.fork (leaf 14227767303) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 16912449543))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16912539772) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (leaf 10604339230) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 12482723851) (.fork (leaf 12483387450) (leaf 14227767307))) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))) (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 83572547584016) (leaf 86871082516496))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 102264245534736) (.fork (leaf 13892714512) (leaf 136349106503696)))) (.fork (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))) (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (leaf 102264782405656))))) (.fork (.fork (.fork (leaf 13892780056) (.fork (leaf 125354526933016) (leaf 136349643374616))) (.fork (.fork (leaf 138548666662936) (leaf 139648178307096)) (.fork (leaf 94568603549726) (leaf 95668115193886)))) (.fork (.fork (leaf 98966650126366) (.fork (leaf 102265185058846) (leaf 10603847710))) (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (leaf 138549069316126))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139648580960286) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (leaf 102266124582956) (.fork (leaf 11543371820) (leaf 13892943916)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 136350985551916))) (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 102266258800686))))) (.fork (.fork (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))) (.fork (.fork (leaf 102266661453876) (.fork (leaf 12080242740) (leaf 13893009460))) (.fork (.fork (leaf 116560312827956) (leaf 125356405981236)) (.fork (leaf 136351522422836) (leaf 138550545711156))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139650057355316) (.fork (leaf 12482895930) (leaf 13893058618))) (.fork (leaf 116560715481146) (.fork (leaf 125356808634426) (leaf 136351925076026)))) (.fork (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 14227767375))) (.fork (.fork (leaf 15301640271) (leaf 15302516836)) (.fork (leaf 16643981391) (leaf 16644694136))))) (.fork (.fork (.fork (leaf 16912449615) (.fork (leaf 16913129596) (leaf 17046683727))) (.fork (.fork (leaf 17047347326) (leaf 125358553464916)) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 139652204838996) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 139653278580836) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.sepC 7 (by decide)),(m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 8 (by decide)),⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩,⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [8, 14, 26] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [12, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 13, 11] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 11, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 31] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩,⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.upC 19 0 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 27, 51] (by decide)),⟨(m.upC 19 0 [17, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 52] (by decide)),(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.upC 21 1 [23, 17, 53] (by decide)),(m.upC 21 1 [23, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.sepC 22 (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [18, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 24 0 [26, 28, 56] (by decide)),⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.upC 25 0 [24, 29, 17] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.sepC 26 (by decide)),(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 24, 18] (by decide)),(m.upC 26 1 [27, 24, 10] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.upC 26 1 [27, 18, 58] (by decide)),(m.upC 26 1 [30, 18, 10] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.sepC 27 (by decide)),(m.upC 27 0 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 31, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)),(m.upC 28 0 [29, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [31, 25, 21] (by decide)),(m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 13] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩,⟨(m.upC 30 0 [28, 26, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),⟨(m.upC 30 0 [28, 14, 62] (by decide)),(m.upC 30 0 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 14] (by decide)),(m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 0 [35, 49, 1] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 50] (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 39 0 [35, 47, 55] (by decide)),⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.upC 39 1 [37, 47, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨(m.upC 41 1 [43, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 11] (by decide)),⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [42, 59, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.upC 44 1 [36, 60, 12] (by decide))⟩⟩,⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩,⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 54, 36] (by decide)),⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 63, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 61 0 [53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.sepC 63 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.upC 63 1 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [59, 47, 31] (by decide)),(m.upC 63 1 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 7 1 (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 7 5 (by decide)),(m.bitC 8 0 (by decide))⟩⟩,⟨(m.bitC 8 2 (by decide)),⟨(m.bitC 9 0 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 3 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩,⟨(m.bitC 19 3 (by decide)),(m.bitC 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 22 1 (by decide))⟩⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩,⟨(m.bitC 26 1 (by decide)),(m.bitC 26 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.bitC 28 0 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 11 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),(m.bitC 52 3 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩⟩,⟨⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨(m.bitC 61 0 (by decide)),⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩,⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 38 1 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨(m.pairC 4 0 11 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩,⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),⟨(m.pairC 4 1 28 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 25 0 (by decide))⟩⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 1 (by decide)),⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨(m.pairC 21 0 28 0 (by decide)),⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 28 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 49 0 (by decide))⟩,⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 28 0 38 0 (by decide)),(m.pairC 28 0 38 1 (by decide))⟩⟩,⟨(m.pairC 28 0 41 0 (by decide)),⟨(m.pairC 28 0 49 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 49 0 (by decide)),(m.pairC 38 1 49 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 62 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 62 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81369497767949,327691245096974,362875617185807,433244361363472,327692318838801,433245435105298,362878838411283,433247582588948,59379265671191,332092513292312,340888606314521,464033908625434,464035519238171,85771840229404,94567933251613,94568470122526,367281180872735,376077810765856,27651248161,19596021794,23354118179,27649085476,62015180839,53959954472,57718050857,62013018154,195734815412268,477242008440877,442056560644143,459649820430384,477242006474801,512426378563634,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,178141555494972,204530908565565,204529834561598,239718501879871,521223547293760,521223545458753,21745864771,25503961157,29798928455,208932176760910,204533591281743,208931637792848,486042931925073,490440978436178,481642737930323,552013629591636,543221297156181,512434432610390,525628572143703,244120844341336,239722258862169,244120305373274,525630184984667,521231601340508,552018464051293,521231599505502,31947657311,31410196576,33021464674,31947067491,31946543204,31945494629,33020809318,33020285031,33019236456,26577834089,26576785514,22281818219,66311589996,67385331821,65774129262,65773604975,65772556400,67385397361,66311000178,66310475891,66309427316,60941766773,60940718198,56645750903,302267762492004626020765816,274910391472249,266113224183930,266113223659643,266113222611068,274909317206141,274909316681854,274909315633279,257312835670144,257312834621569,257308539654274,547622564827267,547622563254404,556418657849477,556418657325190,556418656276615,538822176313480,538822175264905,538817880297610,279308438048907,266113761120396,266113760596109,279307900653711,279307900129424,279307899080849,547623100190866,560817239724179,543220758712468,543216463745173,279309511921814,274910926442647,279308974526616,279308972953753,270508584964250,270504289996955,556420268658844,556420268134557,560818314645662,4107749085576597664,33946116849130403926179,295012731564574974149791909,2505885644570463920013420826791,27451673835331179581610,295005647204103767823323309,3367337155829698736959615799470,251482546378130106297258160,311907879299243541086212274,23909610725211147210931,2416152757,6174249142,10469216439,36780085433,38390698171,40538181821,44833149119,4026896577,7248122051,11543089349,37853958343,38390829257,41612054731,45907022029,120960507809998,129756600832207,116561923903696,116561923379409,129757137703122,120959969890515,129756062912724,402469848453333,398071264547030,398071264022743,402469311058136,402469310533849,391706724319651455163306202,33650536567599693697244,33945864629959086248158,200133935993055,186939257491680,481643276636385,468448598135010,481642737668323,226526510551268,235322603573477,222127925072102,516831944216807,503637265715432,2337514919485463383937099796715,101210296557,110874169582,257527913381994995692802288,276870726549865660946780402,116241502451,111947714804,111947911413,110876397814,3733767402735228284338795843831,658865096222756303902982649870322852565241,473913975381508598435877114,2476177510334555939557612818683,494455678061052546466844925,273243506387217992029409534,2060145022143449308805405741311,113021456641,102822875394,1911606725867492890238977347844,85080409585223917500413821525277937927,102823137545,3793203040733890052314861670666,116242747660,30830500685095895032031022117589262,102286266639,113023684880,102284235025,297423793991242605182685459,28042366043830084112661,229723062631056051436032278,478750269027835068952154394,484784271504135513069195549,272040926355635695628194078,3819501137640591648,3070237586602510439716137668897,28485177916386451001635,27747218134252147839270,307095643360032216690594087,3783299521305122794240196153640,470287788290532664729211180,470277161668759962972721454,67797605706495997883648211980384342322,3070244840157428127491185905971,24015571433298488652639064568369461,233350725533615477018628407,461828407236833154376339768,3763492480381354750471275680057,111948763450,28883300220580992939598538756723003,301056475002715806500065597,3050424501049752422387882791230,102286004544,111950074177,4129922732009881355041239863618,102284038467,3773381483992414502928971338052,3525797111177821447951515521350,301050276302176920407773511,114095001928,116242288969,3723878399419406515654096589130,10385831768338971542009828030419276,33208120860027728302413,308304126367774272855413070,2079960525695456527984223686991,3050428136091370625695795515730,2466237713242430244858865783123,2436495720376259463441191571796,2466273982050450724810612576597,308303240906033336071000406,114094805335,101209903448,3763492480381408740881655828825,2476152119350389026202514788699,101212262748,25151356598886822673028004585443677,85080896432399607344424866670119424351,29856974740725743986936139547644256,3793203039553154298817187156321,24989077542822864908519858592584034,70456386216624323759461067773664432486,372358007887384040822149481,461828554846790351815905643,30992789678531565876414272769593709,30992789678531565930457468298039662,101210493295,479948568225676996370370929,70452816175774495827795735522111000950,479958604479581744309408120,70457359891139638563532955323616924027,115168022908,116242682237,3773381483992360453135567294846,1911609144309554032844085170560,1938453072505124126963317885607733932200321,3733752895034952956850417570180,10304662541229516724192954207572362,308312981777792938081489291,1911609144309572047243131654540,30506011848043778176258150432543117,461828407164757958756635026,250276129856198639027949973,24502240263406274219370601326875033,3733752895034952956850416652698,30506011848043778176258149627236763,3783299521304960605267365433757,19797899912666431536179420566294943,114097164704,4209150892753042071183292895649,29856974740725743986936139279012259,2047375332365407694500056957029573159162276,253228318989209752806616308309103350186,195868859424670205243167149,101209379246,3733781919733707576651456385455,276870283918123871910334896,3723878398533908723922275439026,3723878398533908688737902825908,116242878901,1911606725867618993227567108534,30551285345448515604922,1911609144309554043844301951419,6302295199636335897957053075642031252656820815493216899566,6302295199636335897957052751123477594230094032337196323320,10102979928532426211707642188426601780610852886804021154301,8251972702171652835606695990651818791695290879]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 60176235349634140526862278262991270995018911119610838343080608949589925358411947759953185485487099519695408711897775949128104845117132440525403488745206935108900974482217777949554285515865367514515453427447085910090091608988369662657775117535509239691473444609169814148120748745619322710741750828985186161876683905626375051779081288482602506655842263301566576728487523526619762597691847723623753011406437926239545375691312854074202137736021109021091216763236574948218243071241025682282703962864809601922726298247818157990874061524367283721930515890157624135946040968051349875433873208640358893166712623350565283085896704240680931149491065157102069001820381298277849706645069307011062974450708238952879905251164550414385801364322625798244092980934352674728816725043813098077308642492172688131793197023452706171966833970271670947618194189065588073893149258316126961521424193272172435198450768328990292454902969982819557228411176544457002853884147213085721252129281905002809237216067058689791372625042456545889040327392082864053215399174246691760614032928390907655273202027047153398541116970252954745218927718126119582680516053354551542286784440620800046359046231086633792424991734808758259765843902087911766460148550191749596811111621366013557740384132402235163907510065749865683418710770253122762018599280186331611906906797815995607500211673106245723302027536494129872769396147583249429208036260720098757899612130865812851968539266461480229777625914640017686398283158201853809366422253529755478768382109439636017103440212482845855873931841146318453680318047327598155557623948985993922752174908053065418847703976325447313094802424590318350459762173655526431896016927828725828876444537258391541200543068614471617680673777918424271857880288264949848074074614342100529875337354191770942153305967402045873339501234762606093088139331509868947535404779873416331512303440636985121799367173040365502738462853840427342443489907011286237707543516014552560185476902883242507916672968775896191736153044668823797278914527284298392131154709462059844409718660665083489052863548910950171292978088241019682046990140456107324732553908123964846140640535764334547526472063942042861121393129886355594013849899896188912398677242305575037279114902189202215943675430909483794028395866138179874031163293746977816100926197600934167194494167554348761319023580560002965600993607263901558674001454102614671317413865760736486933057228086423004158920074285794705360824859408799294697030643971561285276458264059777101127793466462292209056892502505899537934432503753425745164714722718732799015495728552010784754977758607086528396222447791592991626538733021576182152676169980042965111529488401931256673784371700114409087366158107161235899062477125885799841961382163766061077137295289191460432087901762817539014513777611343442125157530624377748109283120502365955878586169868341204900214824557554490968733978847600235630078406635530985438455139029994444181195356579102487531513300549415699303170865645328167074992969300344232981225676844356425000687029111170251620016486872431730696321788779706999898845183980693009869299136748556499471974227418033897132709704353658711913670068406274146482738999002880480380980926141220126965669846519164946255863859509285989046686945538564616240997411862623418564570651134532192806200814328515020272842295292513125423689597975865580997525737712178572340338803486467715413475137605556660621641683252588303552760223912495553315549161469609543004860893201600520584312144264151987702089816123607409232079457518888185199095218019198081132902142160313888132044499498680467807571976067150160922514443475785245634410823004127060972560660057866407519790799091744240992911907976259161732002123986241011764710665597981202107178956342888873277673887775301151674701418123784426621883505057773614983481320511541358771325219480819449459240550910082803139409961158081608506745510982231457690396909961137828945379600065264874764209934699977380802101704407511560300400332083076494655141703464363390865071502138932113515058091955879960607544350273485484521554502798812881206997878090331138186595715798965924482448819928703708229180408239272177144276506478579871895886267154434)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [29856974740725743914825768682164764,3763492480676610742045980365344,22068380834827200363113491885986338,2436495720376259463445486866983,115169989160,3773381488715303467134850044458,696981374102783336583550534367036677165612,85080734083956028483959120700346536498,295012141268764605510226483,301049685988345562901713462,113021063735,114094019128,295005647186089369313841721,24015403004543193405159708329284154,461828554846790343225610811,1822468994867658184605565194812,24015403004543193405155310282773060,3723878399419406482655862362693,295005647150053973879329351,116241764936,305895129976429694563029578,34831632655246777520716,3050424501049698372594478256718,111949288015,2466271563903663596975080739408,273243506351186963774804561,2347400303698572666690706477651,658865096222756303902391921652823510094424,32470161148251430589026,2228553225847625515833628430948,454574999821002989960434279,304682956502802060767793769,3793203040733890052314860622442,696981374102783361978372380764608531010156,2179007819572186580172700783213,277154422952952319776017004200585204347,23909826915584906826367,33649779844097590301313,36601258895891119215235,23909718829193849737861,34684040540910610682503,4540129834176254606,23909772878986988360335,32321614270791040504465,3783299521305050712447506158231,37191554706249824998041,37486702611429177889435,295012731564574974148907677,30506011840789780536690616122512030,3773396000105323967916474634911,276872497779647279658537634,51628990822562822698019937495222973522294121111555665453945507,51629113452142761515822965920026098685363063751007152769372837,51628770128233314657425305515012982607958163572701987542962854,51629113452142761337389760474211568727002759142783971591754407,6302310171990796241920233635529143090305220649619643732648,3763492480381408751883483222698,32174472690159508329131,34535655966782998516396,33945143970446965805741,29517817271173190390446,31583672463447323906735,29517817253581004346032,36159672105764133966515,31436639013189729227444,340930363327552033328272053,355439244482743809409618614,423138205676134613663027895,305885389230775280165753528,257528946796054668970463929,301051014243997462827766458,374785746963422407639732923,297423793973223807016080061,1267801729533547841065361478334,30911660032861337989466484223644351,35049271596843900279592537636475584,696981374102595161235098419262847787504321,493257378863210619048628930,4090253029095270880087980479172,4209143638755366494641562391238,4248735956100614165207198208712,4129915476241102157048018440906,113023029963,4169481191609535217681524429517,116242485966,475112864947218479671546576,475123491568991181428036306,106579530451,6302322144612387684416599288040486649498107920724872434389,6302322144612387684416599288040486649497855719145739686614,6302322144612387684416599288040486650383731780248025731799,6302322144612387684416599288040486649497495279442139124440,6302322144612387684416599288040486649497999834333815542489,6302322144612387684416599288040486649498035863130834506458,6302322144612387684416599288040490277899060387083931914971,6302322144612387684416599288040486649497891747942758650588,51628623008664679910740781367627785488231931238388955937542879,51629064394321405718361280147985717067940579369732004300231392,30255578934535570723554,34682797512225863111395,769323143862398430240060698270842270477943284717359846,769323143862398430240060698269631426196944989749285609,454574852247070182097588971,1257898213499720155471990952685,295012731564541987458781934,51628402233514130968793720752327507652243520227541007151174387,6302310171990796241920233635529143091781374506682125947637,2416735833167861145145346495222,4576066273292423932,20447046011897116604632826269274879,308312981777792936201655040,30831778316589461103425851427263235,2416739461273719753907621892871,268409573888093161519682313,229723062631075843718976266,3464741532812840449345654972821043473847390171179731123425065217331980,6302295194520767940525248012278569045582604033215184540432,6302295194520767940531230430784672230634329480064794923794,455783778066684812883104531,696982703249669319147487277505383587353364,2456291877425353621063954338583,2179001772729533281170834887448,85080896313483610685307660605617279771,29857776927082192858385963304620829,75729799970727545523862041316817633639645209935001110085571381,85080409565402373451361176314947867455,2179022327420179975438831588161,2228539928991595186434796557122,696978715322273223973710376501422668944196,24015403004543045831202720606360389,84416120135610192093977317069605344072,13203092067130057774983161646336515643766772557,2416730997464582686614689026899,2228558062140731386156382819156,83764784488043968416589407751171122871818587951989646331876193,307092543226093552830649188,4159633292952730481638818845541,244588337076039802588686110220977738598,422939871096947760896625769345449310164879766980039021675781854057,37191933081186291553131,549962108708018707482251286044621739856748,277153449228916991009307096971806905201,36306615475246240863091,82955768692,84415795537818699746357208496049623928,32026574447605503366010,1257893376615039338133994115963,658865095573719212305854200108931993080703,3060328028448395935792596390785,2337458098201018016701543388034,3793181271361012626553894802307,2228553227175809090344280789892,3109858921414632362678089487237,2337514919485481402737951380358,3464741531004863468145519635211548515796697520903777415560452923233160,317309547632615659758158690172641915485339541842367374,2268127411667122595333709861775,357857391305911442713318289,22392978635996709780170508754621331,4040787420632753455921579234197,3733781917667456045622029194134,696982703330828670540887690939094566998936,51628524928949698940038552119443392959407709057502169330389913,51628524928949699519896043558876262475797145868008272044528538,85080896432399607344587011642351162270,45677323562231731524274072920384882694458347557791,3464767861488580067529718378102854475553328926087982823336400729183136,2337507670653596706381431477154,299849025210844260129280933,1350402617231220314772453588674158735266726,37487080986365644444584,2931643918988356115240302416809,422944291231055126262152062291257400809267939548103128808120685483,85080734133499023252970383310096470961,164844069486232948137899918192171684787,3464723429048318834224018743585673997675146188574846697824017332868020,27452052210267646137270,24096770406033785638477357816878011,6302322144611763203656691310984627945410856397071111721916,769331183548727672809374672961972592375145707328541630,34831632655242214118336,35126023839124121129924,29518339723916216669125,24989077512599129068293971209982918,516713542176878468666013457419403722997683510306693115406431949779,696981374102832883207163850541287111136214,3109856503562993133419739550679,10225193418219527299371861103900852836386578946086748230635,51628696580425821138706933913173909939499700583044539980485613,2228556849082877147605302121455,696981374102783355926363648201103472464880,85080734133492979066594167933251490808,422942282509459945217714266744720743480781470847985860257349145593,3464731657976906488812835389497241530094266731269439429172272645313532,251482546378121308857996285,3060342538067312797528396534782,276876482852898333780481023]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 21912488068674638863813787421667711331706704699346151913068028843963149595764229727793731295827390290524490429058825955199554734280752203592735749846511161296020506851955233664534867400565363270882110922857403036224901918442947160401753963205440147328364289659390127894754464625408642555241109553290764975117588284419675620131596767366470010608594271353554370951524281758098258278060510867863744994539562126304518405680008720336687769318633368333267967407391139338609664960924598555502388391261410601082828677909100081281602475532382751657444159828359467597556927427518499322476342779334054100830050453666166139051188762972088281588871970754076760431177065035947172882996704996915557518995107418822182890677092220743373185406071499549022055804510789055360194364095714715968738936447638009004198951047444147969345830341210421432644315840240181132970461558908946458849186431853170883481179021704447574573848989369820579461143778542501375918098382934888383652665910011811377795446917235301205529667816113509738892456661474193252040779844667976518439537237024764043993547747182371136214976751664805479622912318234270884778341162460056400437432874878382527762842386292308702129111273507434553126661322880027099530463488269566528423179991261288407512896611433771439881480868503238462958454913303001019072671538774842449537267988262982889484703120277223835200714885374523669463429461007060238380941535457415588967865251627059444493569414372065533086158211161815040561323172871711580805627034841535316741243262337672220552709533344840335294192198137857670341524495385192237620611351985469637400814349305186177952085037209866982335977136636560940966846156793896240358332705259164339541538454625061826866645927292065403914170830156698647752632037758567890996945110695932768342308257127641770116445237711109931480656405557197057708643637549790497309291553007837025435511491856040909686383833600389973821147682919751895544160373222872563126173931333628138886564439975638950615492816411775129786229058133093222356442006751429592567038790060062750740527291560960140744515024175635650413203068298528698240840730905751562316829950879706341290329903575228488712907402235464760880699797560722249841407820075613674531921071194305718507448624061565769934841349993545902300602894823197172265485724523787846178838307707144778549576874821172853924936420854180135092265704202252312969840676318121530087965340878208776406042350551378077678519377689495706345112626787931042731195063220517052380470738651460969160160944546366985038799026552624705644094827232290149924121335406971310463203454630359810690354666951993155975008737252253913014886057519589733349748293108515971010742026082189486649768000413961822118911656891632393183579307218879102255244104617092720557162514817605599625107770523378387017840872245414505830687999655553350220918507443703540515116790636269364595758877102635356435623956883974502466543469846950843532724997448007000952522898108827299974678524295157187054104233087593408860020282299586296017960364917033414539788407598303188536926033747197456069144422787371562462655082659721755779776934230320956441580661859292749144998492649874212151961780139179310214215291678619136501715641642307119618089903855239920822815005788090982771206530374731330472170320264373978784028062198490170440085815475937261539998376959575186942768128405651288263159517495907598874828730634848872316649162461283180909699663958768565866180118570396095712176773942103398840196891563557958049385189255064907878966142143587160554076189505363410248385993990064461181703971196307519441113400845470243617504359317104858462898429266528867750677197959723042699298260412786273724108119814476416854428327128089132)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [461828554846816746537980929,30992789678531565876414268742538242,272038565550731833475994629,3050424501049752422387882267654,51628402233514130968826387859551917744736004189867651039007756,3050424501049698372587767829517,24989077562165678022353925388407822,3423140386208715792,37193104124854432076820,1238086335987229873867779773462,6302310171990930008275147182600155843853134891085120967710,17525824341162468728607610947965985,261155133526676654541411363,222466703393909317098968101,233349840089919731243095078,304676020545159103629890600,257528946742000473762337835,3525804365175551058874964513838,36602447773617727247408,275661652219459536560624689,3050435381382074904257051628679,36749391391605303514248,51628402233514130968761049657013442205890051069569118741238924,10304702164991035805212681543062675,44214974365898902536844484252674918008472383722645,2416735833167915194939288622230,44214974365894249751705042562472903095274088567961,3050387024349290319090063021210,2228552017807249618943145874588,295005647204103770776638622,30994037593426349195068616033834145,2337449635720280714297320445095,33797732162838648165548,3723878398533872664338930373810,459410703171492704633394358,2416692306525116194132773704887,34387757689040325973176,2416692306082340262380816700601,3723878398533602450560311923898,1260165177169609706096111527340017896493736958324053180,3644650234838800546445638767806,769326433668520682250175946313618359510082439349572800,475123491568997776618755266,3723878398533818590357076350148,2228525421439308221874971841735,45677323562220431382320058271890768614548440290521,3050424500459348492647939052763,5575845161403293275908102450942037030537991404,33797822254624552359150,295005647150023189973275893,6302376029812692919463390122953457349745107238880409851169,625363248862177752031207093051114491096197287082891502167722693933,85080734083975374691255843334925358387,2228525421439308221874971776308,299840317068524611945895221,22717170333583424771511195684869431,3882326258719940343936451810618,19148456740462739556785849406526783,37192960029470452225345,233349987663870110350120258,3060255481682175350000681489731,307104349916928658944431428,3549205980934083909,275660471844029208750069062,31436639006588096058698,51628402233514130968761049657013353068162593424116180130764107,27156868263103848158540,276876482798848542256010573,51628941800665908967547859166413157894685210735942057623590222,276871021877967608932832591,272040630973543352835118416,276872497851709278186280274,459410703171527889005483349,243019918301084286475343195,454574999820965605759784284,3050430545678850488933465331037,4209143639198070324804252407134,1257893376615922043660958733667,3723877189607999037300553323876,3783298311641415384663353431397,3763488853161210071018967536998,6302307178834506280703486908530695802844561063002659657063,4090256657200985375872209491306,10304702164989264179202262459258219,29856964834787577992600490628912492,10304702164991478743359784409109869,33832128924828120053757393903424878,15091123008167146522075523541243247,10304702164991035931339861804750192,10385792185695836269885367168308594,85080896402689045958097187395152942451,83086648750910034172654521025814074740,80427868112026271033429461185101337973,80427705813114802182217774076443366774,252580904514281318110729845164036494711,1248192555934793988723529972610682611881254232887858552,658865096222756300276205136945853451867514,2337514925536680037839022495107,473913974804977468530824580,696978714916070380360382073191302124803462,28485195987986680092039,1911609143571648241102979339656,31073919309692027308583129391076749,3109858921414614328486222697870,84415795537755828520043395090938598800,146890079366030557442249367263327884689,307104350925728376260302227,253902993706008952314042989545632241045,272038565226472660842091926,29517817299764519409047,430393531643407235837728160,51628402233514130968761049657175721300640225375576757709870502,210375526448060995361052072,51628402311338727915108442267293349099895046953012554873738666,296213834703536110908839340,374785747035486605189780910,1822466577016127052733388953007,51628402293379795795586313854871026780881962703775208253461937,308304569071606643158717874,268410017024282097609381301,3783299521305050719057461843383,3733781917667456036819493721542,631635859755516942799583328910709858899399,2179001772729533281170834494920,32322569069099636364745,2337458098201018029895682921930,307100807313368986607195595,275666375792860923899844045,275666374730075200696227278,33832128924828120053757395245602255,2003751402991008639111279139738506539570641,308312981777786339131889106,3050424501049698372592063321557,301050276284162521898816985,85080734143383198392956350007671035355,3842681952546502449131768649180,422939871096947761262135053935410189571174320656270593166800164318,6302295194518136120437010295015135359975415048900534703587,37929982867170264454629,10280484772697655330134652469618297667860791753953637465423691801425006867937386576291220022466047]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 280701517769871702498022144923534572366874600946944666348624027372094222320998056227896041368557226679523776508253424033811985229271003260429323346070478278391656180196009507983646107810805280100351074935085867012422677913144170459142302967111845383780986689373305792053971086533335472939019897247719203041737035322226750885533913077140864881983683253624136871666465794686253198171042541077263869935874589380628955918417819369010405966276728426929770100166080920292231107207483983867343041833130165577837821359229077678193425517824592659907077253310717910398559108099343012516226320236682023443499690198780909747948285604648593741457293319364464171036252354600262160687602635741360038692257917194489068647377900221864832738710290766965784802245025295783114781606188629746967974384700778450747980775569967554677955373797119413911873980004060877042625350283780949395458953611241640400304912622444637953400057688615973533280617632733168555467516865557043930120116486008144222859135045526856589820127685844189459455340934501316578915047480199783161158639612287930276013202481336599197083436118782711746684929072652458341613205310386890663245807509894013079703154269119580903162860766794371246079219699867783329469860963684520363932919210015730561551944061897584460802884014927758472089115971185491144206168581183498955041260290587794916441233664502186249000378803853338192440725976478138298965017835224053418399515897794644503198352641778709728584915317463065283993890823246721403239348446895551746389309976752501033401936921374498471851777066714940290172260506195199419346383616842929528643628855463146760535522251149984020180364932718636163290700193791200993524527357454006367283871191110858020463557081368434723949274047071092799503390982299321393950517856237851711732792524402139866714454592135455371460055764113940103968734282312231083298675541439592804273848189317766647278262873817270699500131146756640968689538192380158739872546638200771346424428559999489613029170703838266291284600197092724081557109570707675381284014679345058496011049987949446593752084651333629403618187914896860373946835970062157858009920554139326080465072700324383632040529866014572440059974377861550088144886066363067474121879520910814688642950754808318898490041108193709055800199051834093662362604474212703983378628256904013155393153162570105825971025995845469248843198218455553193128070777061493412190222074772273645740266372046284507914942176696117612773812395125567796825148442243120673348132850393014417014027888495976677047827524330527563007649397963467928750277229188532583672297409715273725873626418046201937412017392553760075453487775913006584487292170092183422548811876745135550945315671919110460762547473801638314909543434503106959399255941218248813882792480311672946992430293076077450190709233702898054185138328742277052741679276441015058590249743932446001689015705190073495688218672273367457988237495212035980221888258991527360612645214677368831133270672853346482694925092319748101953598728510347570581236556474883837004199681182644481747831357867124222514226877131554006478490614115299971712356651291338094714006076199569100587721305813853893853992215900259443284057539387792587227390205401013210832700612556481010682405467472168946567537881698182821698053956436132201279576603925700628043164775959504592358793389169016321701431803076355067929151844885292359196313305279732054843628798248616735326513077487370835254785867559156933612088525182983824331514970550)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3723878398533368230394339825221,11463808176851249191754666141379070784111482438,212794558696984751848592967,2228539928253725423486414689865,3050406366572054293003138373195,51628696580425821138706933913173909939499701339770223657784909,2337458098053444077306006509135,167501875925638653799760980394962851408,85080896392761338715544414417597961811,6302376024697437237805890745855694338260277278584304080469,224886916450593578097120855,307093872184388361979369049,156867159850265132530946159167632774752,256319723558434733344593506,301050571432061099081242211,17850679645947489401656219202360934,29856974723800339592247008747099752,3050406367162458202950262363754,3644650234838854613822638233196,3464723424026196057260773306682718393348611346212506840956902247110253,3109815400085126236027799541358,28383014320888590834576583658733819688880763535967139503671744028834141811,28883349732136901950712539292800629,84415795567535306647334745246839346808,422941679686987040120142478229990881813655661547476856742530553467,502931885031655349085836924,233349692191672781339006591,307089591692813817902044800,1911606725719900918852208072322,2436495720228649482054496196227,284124281611710407660213893,28383014289622598101080254928344807326827659818721325395370858163720033926,78947133719417418053939410374922988416436870851182369039324807,80554071763676408329481372467264151018959073844965161874626184,81960142552403024820580589298062668371126634197070096549320329,79549735486014539407267646159550924467343329706395907296368266,78143664697287922916168429328752407190136402086835963565479563,78947133719417418053939410374922988491397503583727359983130252,82161009807935398605023334559605313621481276838747954709927565,79750602741546913191710391421093569717697972348073765456975502,127825732578395796041043958498416514244071603971812370922438337857582898262475814987830927,25317308753662404294966530026375097279339003862596820779185009936213278489369920083600,1279386418870635657972624936279590312233311021811503396913423996050419369810323172374746371729,81960142552403024820580589298062787221835690452155275100329618,25560142365190620428831462764728037141207803243510888537672440472550162446757306504852,28383014289622598101080254928344829107557598789966900054285516714218231445,28383014289622598101080254928344829115533940419413682358358972893866694298,28383014289622598101080254928880128675377084649415599574828442210846054046,28383014289622598101080254928880128675377652626232113612154286082552436384,1285026526745352764367139456659619329644201,232515089055199121890598342378724439384425502314257227342535551207028196054700,299840317266700586930935470,24015492194255641885658020816918191,28383014289622598101080254928344807326827659541419128784807034985277232817,3050387024349344368883466540722,2109703727635435256167126374070,232513653060588323644049448375924155599547960485840678363195979596043093481144,2139382853850607218198875575993,2179001770811053883106263668412,31732093114755835893437,70510708987057719107344109390131884753195305133822706653992638,1747904693427567457814367444613744878696421915224780187987237713251478528636462032694991328962,513810151120622790387406531,299847252377682208361977540,51628623008665410170904938831664624194310610110534027622782661,10385831793732464285973217432344266,51628623008664679420086273380205522356729955121381926788962009,6302310171990930117170157138823192704996774885596467599066,233350430349677102063458012,2456330566888990515666221799136,229719520423813146034935521,11062498240358156778966792609004022008005105380,631603954388920033909855359428586725709541,153191160541335671989429148928061031066331131623205958636407316133706454702412484130772710,19797474050411551790983690829240041,222469064811362123680356074,1911601890016640443947690137323,2337464144601003520923533874924,232513653060588323644049448377386014108699711271978874672083507543312682915594,1285058431381456079921341849630519538652939,8578333432325607904526831816077075343212506393641403616432203699071310735445945441231722392098580,37635645818847963879189,1881890116753464543982989547287,696981374021623979145372692289653777930014,1911601890016640443947690137375,33797912324418076841760,2337464144601003534117673408289,304682955638128525574444834,2228560480287986919146734950180,2228560484125450226187356772134,36601078556171745662760,36601583168238294177579,28383014289623401643707071736659340366720465520378447859728717390730794800,1604554069186609504696944334641,2228556853510113744092419168050,15603808667968805636192429210471929612382405307761622465666743095446835927472284145469,10304662541230549940045854631139135,3464723426235907516602409409159652249726865572409756125124752261289794,2228544761005146494850167871299,244598073632907526755891784118984546117,1047148401282233185271188210889895424166983392507456826142512048379949171069039837014064928594,285334978318753916881770323,233349839945800144047216469,244596450564770259536545607847633000279,1611746113376945159165329068223134148892504,3644649027684030510063299106649,1904751845872339547292053081116527886426011897009052761238425880860567393899059038,28383014289622598101080254928344829111546662119874760731965079261612545898,1047148401282218361168232108043714470162685795405824638959629202589620038280813599191970125683,221260138991747494505650036,103082768645102740868868857610347000954499294065500921295493543971009197069088247527720288259389200265,296214868171627981108352906,3525793483219698919139366246284,28383162621990836925030265875538460802363392281389918330671853214415230868,28383337869874106597861350273012277823486359811720626348440857146954127253,422942081421417287115322570542981303280465491636558798721329174448,168832077873238648771396069388147005366,1904772657454161698115314788298230958727042897159631554178535752213873776448018386,1350391978051618285786062409164664490727384,164838389539902347829720223648913823706,575682211523076933076607192602007844047934484637554998190973268121981104925636982754268440426993651849194,168832077873166113074428949717641893868,164842770758254185276618946430427764719,4716002117452883571392292695636496542615209857999557582677130785710232074633371791749802149383827729178466303]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 79798017900494867765424453713880255277067784041683274812715720180566592086905810571031135319639501184125846383607289461846870491435028051136489017367763607224730008503397915474995610644700750884865500560380878400947958280567447215604927241206547341917740749407902077623692186065937441572215678230970491162886696525744809042738153565994759071671541620102150820052997725964552380228111375063134910652385746008461453172603847115688794395541771034567911813841388819106646109824412549989085946971479497293720109192412249242376994117989092377760801482385392124591664150844146851019230694552369282437674256236908807746362612156664504558556278920193124988425343922977738591712151586407001632874376026133942477271052538640232474657438151348492411016051782811779511284819958147277712015818560697346241350022270253255802901954783360174980020653019109385291044083223265662701974637395096281340931044043846404097184319792988194313564122139666081665516331062169023030216514247635898718555497032515517664955335708200631515350522559913915932003641496360368642618833912814943406266543045757528047049002375244433461296989739217154988270266436399543723010327596055929570862541762817620122619622903185287696789973695026565984706944393997002225921647130086051099633784380786515433395642439116019096571955627501831381038121408703785019370140653807939707300467759030426289482536296250656427116117312753303799375290985339009656678217998784513803132140985187992044234260468880556798249481990718652714843939684978503546788985908236603308570384102932032830535743169116022239343171047669371179405165016296022460361440139930752008178583102982357355122849395256554765536944463098854277933065821286121465597657704771909488096607452619881995030443866792129306307007030718557827055774041562851306644555656395073499075855111609010499686263414015117411834250693219785875339130181862287592679443408052586283953558381857970059712751824660267206550547834737349622235452964028735457648656610733317068475978129548036319005773989689576657444192561441118086764167198683480061031778114173392154775253207862105588142267371098221686176614620982640570406037980899291348528033042971258675751775067520492559766763498591564854314149464599908787742651984424182409751678349731729868414156358062331585671201235108420315738493403176387414829246469654491505094205834228039194101680120620198622186891456434087832617129562645790064801409716000354825570219977765109339113667446503431664159407796677675138101458611109792934436038525396733976738983620740821206780289670276499338536833518590232010952267196505635605011970088872293204002073108002797446461189157753914335974185706379053303481764114286067986345924552615737011745661489259050236189315080910592497645675933010710144957697382149949383947053058888470565322554472592886541068130459802009006092393654461567083604827825132248253992232753935501296836591412479196497524981143627812609068899021388654210386867347337376268550645479828506804790699093477460019909639526579101439672239418415726182430120810956972018156359795753230084756107764695206741673332044238577099992143150240922696364177872328062938201087583146985706414374076188166875789540653110556625551708569484009889394923098619397523259908771726293119082401366526466069067286942473942877252793596113312064504700520426986704776927489268493752721504000061648416198395692264)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080409585223917500359771730263808245,6302367041941571354486351268297682605262420625308180060477,422942885160254415331922622897517339832405861483979486987386394942,27389203308262309669364205307509869384742448185266468363267224413848508817,1350391978051865876213542984664092141951382,18256080250012371000543558459431320,3464761280073001577175663966582277707767346324192308872385104142703097,1047153873780539642237592035829898642790980533986896730535759755408694408328571263655093770751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 367873563561302979895983516196546430654544726566568136403514632513266404487200716854578062457993281332428596351024823263777530303740946141684295533194866142913032086764900861503385744308770149739054938544274172605087114531964115930859991003591394837568269176886519713143444726886917954234497325707763687618219823867027774966626357174513710840189447687888176326169998503555673737433435459153148981490471690806272708653198324619562800866964796438311091208938142204813567471917993608604926733970466821344518654327955006749569911176453115722049180164924804973646927745738107848476937881217976962767156715911936146730756244870065868305074609934220793465195059572400412972466739778017221348145480969780414529039733887179672396145290679967751859817831742382627651852466208475022120060988781416274624247197482315758427335897224022512001068765630588652599931624232439722717652747416037541463550646038899554014598673144443541815368714303386890775491778239565516775306904688344807977270763667280952076390944303936280306653316901367032060864562443515942728966641197679945420059526434871150198666105997135328924053735891880916133589219570843261782419570210508746962062961914144584094479649832997196803578635813704800545242115074707314029204265409241857176162032784309942368847918953625237644947769637252427637125303623575056955140496205875705451721342086268792351366691189321156100945000205901859766147785628864095993482988418860012799901587960221612503171178874347386565745601963197755440942125195874997840112676595024427936284827784874423396628629448282621768226688608795136662035860594800804088996894457955151059546132742319894384900760200550465429336057675455616537339557461353903405936547392978925418029560838041208295845714307909132447318025283547494813466403620822700954044380502952745744201286143177536053047288776321630216282103571106395889316151453128671682160400964946919414320561959232199350972557424735515956842090789854067751459501414118324964549912943119550501296304928736380181663296203723470018093049639187570824400619327230121477404162517782219942524527026264549608636247008143319384664789745971370497914450374035224934953379606684515593847873865259978643284175452959791434439118221827753988928383189385474046267411403139781586569240620046401350373850787105738877429836854245190397259379505054389488565304835666955390289347907837233306806354679336901203449971724299603825131269474306367447405749205266716645310259361390737625382089926600779307953396026094781806628670582882105957996262485541326754140143954677559377436420131696364262295613497095435631869586703060296769673203272860524468686932794581487373027985891531713459373450068038313888518895557254480524954570259926195247905728421392604083554507297340877336832621316157512594492094397071243800748754941)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1350391978051865876213542984657495072184848,36749301304219057396241,301051014153925468938705427,6302295194520767940526577240304066941873687976986532944436,6302367041941571354486350700360503142072799628187565071046,1911601890016640474734555732679,3050424501049752415786249099976,301050276284162521898294071,275662536672268804435385147,116986263029307291246060154489382935360,31436548886215157979974,1862084288445315304944275397452,28383014289622598101080254928701679152329042930640605973402126518883326797,297423793973223808626891598,2337511298758410475642043013969,301053965632928879660014420,233350430385732287898360666,769327164419186896548712994523122502164211570618702683,1862055270683437321935680576348,377257298732733790501453429853545088758155761101794551283503433057039395527517,769326433668520682250175946309989958143284914572008286,28485033816619727231839,28485069849815329577824,499298908349729660140624737,233349692371847553833802594,1257898213499882300444222692195,3525799527848742913905338260324,3723877190198438989235613899621,10304672454430092253535537210891110,30994017786378045936772819428776808,10385851610444499300870662751722345,3464723424026196057260773306682715738138142033864639744239140012858218,85080409535653122159773757137777597291,28383014289622598101080254928880128675378382723630233281735574834928360300,207399393310002415984365813976064796918335816414951802402775020815400058655646888956664687,1747904693427567457814367444613744878696421915224690985006443428182719278682402127687484382064,3464738239995748825733435414476164194650143896027221267274479831391090,9817854989305323991041999526206324,6302322144611763203656691310984627945410712281883035868028,1350360072766606620770122424884635897207677,1904778086091619897336946125821849120313632652361021997675052687068048633030286222,1904772655797162871855549185323442715756589841052559018347187356318598513902787489,28383176101965576571138889825492502038612141822689626542273194964645354412,17850689549465885223316951625014189,15603942081262550198984263064540679798233161512850933422961368118108310504358609722361,13738500533282650610122248238662056440749005818,3793201832398420284629964856316,418007977371861387732578481492113980784147380528516578473999113215]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 49285870940267373764006424162565244716690401686701323706865466977283374288337201852379572502654800619867179870016724313922767755651421289567887099636877337671412494388290126761874831388756726386080601533433960539585384374216448936007864463133679268691711616529732794696309985602735724615045510688785108101072303614714001420439560358417028171684294333538744698644071617005600091513384164594235031203778127886936254906033531814083520350515920995318097301227449667249557748994259527246740548275774394346060599208855190858531347520473535065888221445728422675923750938000171203020801593648927741948935913860497884627893050413356928689187821629522989039196870186308743138663453579509119798114335056131663645419066714156673693352388760728676882106518258579630579274463982898604832419360201688221325810649473528721724225007653961177943886877626584601203371884525649553903065442329168986491233568550971801027364935839053898471294433726588288720331888099506040609184481019654428298192997880525335366643745015554624121744588437399819977438521454956722938854463361180283626836754370388083770876626908553067097042907759121866958285107287640046170267024943369399964299172445842820978687191062424732473694840434892722761145313815860175494981253673939766070663747629508965994113272151051607503974380266500016789353211592259952159873040024733783316701720373751486112280082568960314424941037815616147023699104176663144722383310684803568797707066055802492071002888005626300533736420257104965912877762565782583818404243237618158239829947077560618581951466566163540137280708045103668416327541353475319557004916173247650797770910410045403644738406167213280659922764779637264439604088219387659000388219468473105841465447795118281760855113999574933775883910470983888175755407330011121733046545277186686588518260173365392545177882552418971181685409674556393879636089833179032667001238014100355593180164531641425304927168288510732437470879658218023681004366500584956362865961293556265160417634681305605765723427933735540872800714434955301010766185812576889373214946821329349491984255715893791300616198341415947025712475460566139016725176241877189287746272315879875855297109450250308181664601956123675904397472195731491802518781860269435639328127971871616784382816426248033302933240740623556703592619345709761830005402808797207047662185702590927054924579200792365858737172113800592372488782310286542745514343423049658203094261918525498312180988512564902649967773119052751305588471566148499738623058859200752365584677461980006577697127058695914552178962768345150756875249217768063330146031340148104234904408185669418247811034406709314739610891940373126842251746475728934194549733806191363208272682238883531465332927730512178277330769667287195580709472325768147285760359615785102995297776212480303548506291645272394109417569533894931446258506527403684149682568052693367461653128116643216249267225462142114307919165922061300539790571212485063353531992011696129906373033605362104514377228537676862224749981784768361005088)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [1911606724244071301171686972447,233349397223942375017848051,10884026937243897532069148304969246812118621432,3464738239995405513806476264931007694718591973056042112119866008050939,35273201455162630577405,5709671416650001301326826543223673085729479936,2466273990020326973540907392257,4468072241212071171,37488251812315718524202,1267801731894731082500184087858,301051014171944261736045883,696982703330828668123036808334367241248148,51628402233514861853465866696762600699984550841498925901585818,769323143862398430239979568633636589291602951716248997,422945295591852716786043573124844540463876040791740234504934301161,769323143862398430239979568633636589777991711472262634,28383378339413189968621920196903518699896745301965690888862987723570716155,15603927239068405503856348834352598996720325772527899108242440256887720374498302926335]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2874744060336777053965996269449259970628311572256672349937648342177482951287204755797786479469230342609575095218587032523115557064364286868094485867168011135024657006674131734978074507918603991599466432786789481552798005154153308605223010846302365517835566189817130339637926100990220899711985375439267619384663247170780158842355859479680510183561180205832924889040141835029562140894132069961285955200754504028065082978355998315273136242531737331190906284673589751005779509337136982483429016233020693454951757283034024907141437249163155375566105886565353085877770424114666370590063645862430502132792337135215704660401476249596786711962171049765590737816216931600287641966911832416016346881350371815778285526899146271653130693667822316658749466660833661210435514549530326699743544550797964577189954162561425489398319971659434847323438466591212650979952385309666002576309277156472341959360050705336522410687524366062857735727062548151477158293961063712235952482071213038929468828754191679541867364915560880399287715057139893653652937168265555693796161564835633545439763665245289396310314286734919181743895891124954665558753158541027184159700178939240491157117379729255047224209785236721438465364393069580599754756140508601045611742368616062805259422820708614321385864164460145451530915115591113119581361169338508339911374295350964272273085310445597665925863178961749346616894626507744485683271880710800895189522877488773586035066906679108010734302303378914886543572278004141801914979695191933174067058952352427066133052830888227384053616988766273049810914448787935681360317484816179619712583594319921441416349264252344124031924714876754139888743631504069068628154959907539725441620282343161844196283849534187295842637852217231616780584088896777836596107254752239858256462124705166861211653526464940879194334211463797696323521522066655098923689182442871029692495765707616625696500697857889995714370049242496483552241062023218826403674265550083249735912164437839385621126598648940447470684715958337166630429475389512871791797378711135313865227843151423280158340254678257764186558262464043277877392510632598314874250021816092764980006354214132401437951673274741192043364517945561507436290514244126926129900131181156580740199370469107253491656171982352687037564783590933897254509621633961101679339302390506993688983162146909711819764731916921246816099933835862433038891794526538480316047183868169679368527178760481223067966869887075486134855152530744012746803528913112309164562906888547946770421756243049495328533434449766730583556635071248327582339139795303597590800795887758171532727165345067363810898563705720431215233180600882676977379288631710574481115017550719896242755835855227727507240735114972246298977376843448665388286952219065905391739774778477871446409980873198172912088567360990027556768981352404238868400019948019912499095840588531444623622853465202530499703983173936558333932090012261152181737631176699767081720198378143879529284918048668958725301207165)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [93911516584765433378903755936723216439853324738081,3723878398533872721526152502819,307103759260823715799408205,2456268906358843221425735900752,224882635868984435608428170,20852545626987509634965564717145739,102283845260,3783299521305122776650426031765,307093723763662261440519830,93911516584765433378854227454523484035335715069593,3723878398533872699523302989466,30506011848043778176238358417940123,276877220794718876200476316,297423793991242609478180509,22717774487010436054199505770815145,2357267557714295065875093495467,3723878398533656460770491014828,11348478276731117031084721046133769574831543182182824344350102479557154380406592186551511160069810,308304569089632041884655283,696982703249649497591336151901919766650548,6302295194520767945977076961568376273739476696954152722104,6302295194520767940527242178850221200737060040572419743425,30830530399284500837738257286864599,2638439474836072784854285371886322678543012034987390814398538397557155437748625125,696978715322273208254870365990496103866088,93911516584765433378893852416112992733596036145151]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 577331394139274362797632167876660424538192388103785245660758443671925457898827829761260712730465574204844078577119212871778777165582808995797786546003983847039837453758377848331069533834100537352102556384996098024968614704938023837464079431624904166204211092676461444301311000501026165399357754086759193339376821454274048839845342983655979110690094356271436075160026721852443058465862588578288855243403074072117282780456392022181174230497709273084033297463900775169297772766267648435632305157788341518424049157064221297008656992866033871981728963055415930037670949102665847822403464206725628571111723178761704157225735195478566691048577397843041710610059059319716067609301366023550958927815645115896366313067084410337162149273380191126915989019459870209553425312518721528605910075506709630181153567367472629176154687684935246929407248293169215059505064779335909107307871909833967601278253093294342659740863909081893746387893936832149511117731886385603646156322518249035178573267301489752374474158912117325986451961231505566300742821453324791935399589174926474471610682620001572710494738203872016418775067777287871844594985092042377105462619380851294593552472273695194160592698502415786517111233344946540101847028138244770170277811222149552683010953010535277262994095920821129352658191577976818933299775067410235596641532054591663268222549701553272708742886101854668401516805272259215597307376482153983540784628072872515746222906161516213274002687784954252453336530062291856811900462762288314174172845517232515798402449903600907682037467344694991006367282087952267056204330727885902503444895064916569527508773335638960676001930965568208220416909397295110171911514462700959058112095971816977385825561666405677109408918034514263661894184786277507459982448149342364666607010013102380153641659792735819200963697023397840974564140692030635984767355513073873872709346155123758988987028495850603681538736009233824534207398369774756433785737310340043675338234889533467873291817679831789205514924085564745500525618127602261745670352111757461570562246129128643349925891395778351283132042540808940197776020011168658376590387699220952260825865234489931582998543065618928988019922695519757321215484264245029924888617613513734142032532949665258242177844567503775944516837352369613204408775401565326920340534446211932232184685449233704456407133194608711349220992754017647703908281253379943608684816701382240479435339993103192838306231639518476793201875735131672129584365085690529655855878071873583625645696822885570642396961985062893265234796130461855945628447895577128284645184209551840669723110917995220710658861461395237278187580149219472843012136569313085260574744372954731267705781286417652173610530695531309832788873172392143719248705004316567199618499951620553191785952217557779528918680521315861541371247462260985590218615335066402685039310270511495076709159419300119879313142500409495728874516266257259927662603097927472953387593727225872935423949351243220100)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [24989077542822274558659704872148993,2337507670653596796545680416795,304682955638128525574447134,31436729082983253712927,379621450331966111025307683,37488323869908682711078,11463808176851249191754666437319761231292440728,3050435389646270299072333750425,11463808176851249191754666141379070784111354011,93911516584767427464385399474859268223289049522367,769323143862398430240628605748206997806972226881495232,51628672048512852520288970719008795449392282440820787187589313,769323143862398430240628605748207883683033329167540419,769324606791321567468606088553436604214621545667272900,93911516584765433378943370017684984530688630104261,93911516584765433378943378481789251484361407373510,93911516584767427464385399474859268223289049522375,11463808176851492610398606415673767940595163336,93911516584765433378854225034311021975758035001545,769327529794596229274442585058411642930999725869277387,93911516584765433378854225034901461901304816509132,769324606791321567468606088553437490090682647953318093,769326799043777563822983423794874284823182616955232462,9637101284108571539787525680532591359428328961325972725969,9833260713339405313657394100007830934931527568965473804498,10029420142570239087527262519483070510434726176604974883027,9735180998723988426722459890270211147179928265145723265236,422942081421492122576357377345159730932208007625179310478215913685,93911516650104300369197138573913869866056809750744,769324606791321567468606157881706467530821929828393178,51628402314331883357581453766877148152141571166010629862760667,769323143862398430905404991666885010760659812064993500,6302295194520946362827701678269526589409063408848545816798,422939871096947760896090491538417772625562908473206401483996799200,93911516584765433378923562977056562561478319972577,6302331125540261369471061268697981006909136963395587973346,6302295194520767945977077691735130474174558072666605265123,769323143862398430240628605746998072347645567896428772,769327164419186896548712945000684932106464096488300773,93911695164956246028882594885599056029366982320358,51628721088370160317935418980236206343030455172324549375336682,769327164419186896548712964812561263951007011573113068,11463808176851249191754666141379147750731718894,6302382007718337622932234160808197689198210648414639923469,422939871096947760896090491538417448503183912688324468502264160526,22888972638380242956317202642845653742493913261618604701826664091963912885840038928658,9612581355454717318053792128098186421050529117075057975571,10004900213916384865793528967048665572647294209102896734484,9710661070070134204988726337835806209392496297643645116693,9637101284108571539787525680532591368578796819778832212247,1904751845872339547292053081071622881950014888820074000952314135960694590058078489,5621571819972005344948968736135141383978065249378839469874401896603931,10004900213916384865793528967048680080790489557138733834524,380875801521399921608440023135066585856792379073960908318644752631030732103965,422939871096947760896090491538417773061356488075461878971755536670,3464723424026196057260773306726279193156182177150146357336099133235488,422939871096947760896090491538417773180215663007069586454622806305,9612581355454717318053792128098196094080741816952901902626,422939871096947760896090491546394358208434052187822144036193214756,422939871096947760896090491546394358208442518505482213772002894118,422939871096947760896090491538417448503150062322527280535567638823,422939871096947760896090491546394358208453395000935978102988513577,422939871096947760896090491543735253100529947786290757015554892075,169105504106448844538401380868759297949545728894812231426687555760210197264487773062177069,39315811914743077529285630164836685039743960425069791292509950352881688878,6302382007718337622932234160808197685213479589579343012143,297424236713100378507419952,3464723424026196057260773306682718397405578596264100753324961656873265,310727143599769303879655730,85080896432399606900838214405924561206,422939871562847358503588861366699126910750920834013633924845314379,310731423478581585657078092,3464723424026196057260773306682718395782649052664347357106782410514766,2139382857244862179753859850575,51628868207942083354062841252610284989051278402714081311367504,6302310171990796241920233635529143090305454836800267002193,6302310171990796241920233635529143090305202635221134254418,6302310171990796241920233635529143091191078696323420299603,6302331125540261369471061268697981006908578517041794031965,769323143862398430239736179724437398704876700763988318,276876482852898336198140255,3763492480381408760679576805728,249913362864823781420832196868780630370,99061637476,6302295194520767940522589069459637824374897539471254004151,15254214270175963456093280316826042,10214966463680302749065745340443648791373029821,84415876746694950044855696171990294974,6302295194520767940522589069459637824374897528476137726416,769323143862398430239573880825062676007970360465334738,6302295194520767940522589069459637825998553414674677014996,51628402311338727915108440272964528061130447749144961411752424,51628402233515957979693856232995616246237451376996037397094898,51628402233514130968761049657013353057280932539592503255671290,232515089055240260910773830691448676959605193252047621166731473724199434232319]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 51675072819183156193736896169106387660167939463973970646054335131289413268349129728649341380964226641511479029810933092663493781965532569589916368917873444017799884502505440975869791769353994486363148330214297776437818174204655528170486112741346526358907091156234662442001430983160064861895255894545004903653431294553906615505791716768848702246433604729051642833781639350344041759077745597787426445941442716380702298233427585588990740532878250359006541941173125921016792242453066326819239268460599262066207517126804930838940857795735428245687576151866988075532019162699429811599503505515420416996059446608921734448841425936295844518377822571631092992356559734446079532615582523416646121550703649716284337208806988292937654880125343936104223171408331229754087939430392455282518981973601828526660546783172498964769179917317008193104750359359482356522403098229597588066291112381667781330189437407450316967431468116721685567429437226179080989854034819799291506368947380383762664473607245147475105390692987529836494059757012462756297034027988428130833998552205403994343268937368983149576584461526790906024684509904105587836297463005584912587391712630797070086357040453036270462691034003924294919078632470941552582345065660248495428469257722870628251749402497838114428233935556411225041383617600768724507538857586320144933403029988591789488210914353440821043279031329410841446306633376816562556705111934451734438390707151899707576534664169147143790507481021110265492588377881374509814101619888867423477076302045025736900502063448909848557618073931494352652952947877448377806282982553723222222523702525516530252617983668601038317834690821382185388147895260186288651265903099023385854628971572951299848826248957215013186333465444471943891265039124025147476954464927886997675343648152456607914765764849668799504670404531809103325803139469036160721511925997652295308155183302536322008450725871116207945998235518058709482149864252832250997218029037451034943706879412354045302141053094934524597771333186575901626800231702632924393410122471720830711009353963811728879273432343582579717093417558591249823991600053836483348435410342885718722787384374058072052009698356906156496844378263760110437787558817232743334834884604175974825856059234686370349371585681340297867539116730513157549806809975450699954662974185592840096751985366651982117544848396023626945180884991557557105451200730680373488207750124753287357251458904471536426106306542664173867882428660362491919717668910668467329621588977652167148715164510976563991876866405847349144157828476590745354775393359245467784346435073632599993174379667328871873932573143767433828822962862755227676912113518061080584031852928652161637115168809237143355898077134639100677012201491253366730434827906613993777202741202485895927009220689505687140164957287995129583408279962637504012327320072024929761521043112643101506690574772306543895476632297651030520907637045184095232627424942075346813240958569851513874157005940426632121499257824225910566015392320534168559703856954884406537307669193311926387743403351445699026920258390541249875634565042020258850697992863162815225496173668493574146843598868306333632392740697872327949440234061050491030086862007209391996264690280585957213032294528051924941664760166206018942736915842468046595059053820241524613492076629237689342293324404067405966833878218)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [769323143862398430239573861018022195358263856308986395,51628402233514130968761046330373253404793128191231976624235039,13203641920893782702312004390577990345501221412,3783299521305122719464814518822,17971592004933866245552314691198621507862265422415147522094802449921984435075986629161,3050435381382128947448821457465,769323143862398430240628605748206998041159407504761408,3109815400085126236027799708230,22828264235498188922850969458257463680203777102571815406965771758788218046179865567816,6302295204386216230173517305526991995934932519307443479113,28383014289622598101080254928880085114583200215720194598360149995963064913,93911918172426841094992180946043696038204931351124,6302295194520857159846906500933191431665246557397100831317,10036337252264988634854039911206729518101439065,3050424504739119251528302043747,93911516584765433378963177058313316427906392826469,3723878398533314187198811382375,769323143862398430239573861018023228682176758705070696,2545511821136540349701912437369,20609156670632832178586603949400705,37487134912991731491458,93911516693660443335077277614884950215575437877898,6302382007718337622932234160808197685213695914094867292873,769333741176554885611844861573965099273607378279277258,68697714047903646891481162340115259156244784030415,359169091910535336504712731455545639876417560198569571587534392550979503956691,3763492480381408793662777598677,310727143257405572244054742,37486918601672762565341,249915310332793356762895686434809455335,769323143862398430240628605738535000954244834778194664,93911516584765433378854225036081909406834151957227,380881433777830706934879478617800179869471624303711320340577800038227471803200,769323144754466351800952929468119872217427702218793882,93912587194764187253808256314329961963827221537695,1328611916459499692742634096122130757985186,180784175798904427588505267738562012067,100624881818295279638166187168456716595567282825560462504375062185793381017393448922206354901220074408,310727586555814253532685225,22717140643576434645281518821974955,6302295204386216230173517305526991996820376234845501957036,277154422952952320513886767148967273389,769333010425736220160385759732762241744242459456512942,6302295194520767940531229538259601168043995077888842179503,372367600248352166950609840,310731423478581585657078705,6302382007718337622932233106013922093250130239802678485943,51628402233514130968761048327785416709205490088641549118514151,51629113407228621896280177922303448834573813493973751077577727]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 65308754814836862259169969548206819466729916668364172042786069829367768770823204174573607676702228728844893817933982614427203491221651626213659569444950060476001374326531119973088305682381363252813498042513923726388283956089273031349232194897619526327854722401575926653808305647158610688848408082468977974755628034228489967789316676518447835704980275023758685812827251500058199630715954170467067997020168055682395613632064303921436651245827769905622046692573583418431990428427964128312840520826139594331512870534081509227997194178514637069119114186106903068743270989446505034345974379469229344207324759327119850174553333862836282948520662640216345963459006456246914190935670415505524474682916581921134152081269611144323247054375137474551186613454632308603900738774880677020678664145024858517966903298087744067640811065035291423522197395345941735220583396585059993668867377249125684433232973659938762000750692928892970875971551940850156275173249042947474442490201212953424675778398339658402779639397885973002838609960328556874777949483029870994348664932402297047644010459423858606469647193270644819209131314114785419029864433342678154727907018502496796211179694647283162160471674528136018367956441636881521313586592174177662927754583924045719000369527640326780142471462162792929460752805484750058839645263686681705880161208533945635600505318359781792743987760486882976595381283715747193359053337349121131060336133850017183221046587154325113019816874442023644720067080075272938995068429323052676827355043138282836119925382256106518145294034216599812030548243733340672258927139315427480010956594710118973298454756624454839924483398691715050094083442613697001418472416523494679561371552884573285200506795318103779318122809053706657635702245515455562390759638938896178984089924280266687159416162365508316393376902187651601738420815544046989987051073795547523716890221370671402082668778331656667756663786850817212381603844019808939674726407342767515081142067326018913208748889795752491778765856443995792276535895643902348650539691543919376960350578317772020934372777604946815236110620078298544615055429973377475633874960534916335511278025875815972177358607707534677229331526069622136517442075653062890268588160540405182172959742494090574829331404295784778915288890497200312251939620213832129034958747490356895875503532180929072536484792143573088806414374103533548339540756240978205618684015297067851739852169068942986322403499576674904946032542240117172684793521191734543746171334885272534087120118943430805248096958670672624315782726473390309008303726247948026717201794556656121356569924459557318483625048388308160199127113725512011987379022426213996163607874280704659506854488050843238588279264249204931739519345878233509393119523438778635393768509254419562191824273126013634665697104493771718882873649305833402050276052984254290396702645977549072836545931622141588162589269645189224377009161293806254808833559154715754515655780605322689681827787187276099346666732956445689546678658615012838328108734082052192832864083117977950366759822649807777650924455102142013476046070908752)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [422939871759084612331458131164792348979553700438698348465045677233,769323143862398430239573880825062676008113297245381815,51628402314341017965833114926222640113916702584919594131301564,18700263314425428074410134889277173539666052034447687623380909026027925834907786028229,422940675350628560498831444100902370558169799604744925606806070475,11463808176851249191754666141379070784112108748,372367600248345565317440717,769323145066676784580381653443573970698800716303344846,372361697308262978403542223,33832327020623619678736363153401040,11463808176851249191754666141613409698145674450,769323143862398430239573811464147978747597402418750675,769323143862398430239573811464147978171066281371149524,769323143862398430239573811447212833697358838338462933,769323143862398430239573811447213276473277392934642902,769323143862398430239573811447220360023001700086818007,769323143862398430239573811447220360023001700087080152,769323143862398430239573811447212833697341245615613146,76737593908561306425069212497954038491125025413892387433129179,62275151510230393945191553666883565147971362684353106280228060,377257298732733790501453429853545088769052775050746918304976608165967591253215,82964478830064893742794315605775894972310993451180329196430562,28383014289622598101080254929013933149893853743176224894312069019233461475,63078620532359889082962534713054146449233202159093842136638692,422939871096947760896090491538417772922686651936565839489499538661,422939871096947760896090491548388687098827686707218152037180286182,628634369298934222234166988783239483319307091327608684242145682663,516740059401092211367629084369338431679305558679009502978538513641,19064343256810838847944512013786877835266954139992771740473084153576783661826984682731,510158041171807387199009207639109678914359378393787797071741953260,3464723424026196057260773306682718397892326711354651994056812380333296,422939871096947760896090491546393709131718696492508998449586382074,37193103907136902571269,16514590335764569442362718261080982327880460249565247292722489263165901183472925549830,769323143862398430240628675076476418401314842013377800,6302295204387108287204047884127736547693070694762100860174,1350391979025183850282690863001978992370961,6302295194520767940522588663375626773522880108091721393427,22717170354137377494392722432861461,93911516584765433378982984098942260814673477936446,30923288357045751963764967036307756738066970393509373150827471749444281744,93911516584765433378854225030177618103616975185399,127825732578395796041043958501429989033530981196710502136150269002113273798315025601013246,19064343256810838847944512013786892801043586386168801445495096901747127133793325032959]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 85968830385921834387003748398446127889353667593058911065290314733540436759804049253144736138877833002321901094945840235816304451447357305994449485963119990944342769981091308409221545781003677788637618446614564038110262741216823535649298092401575002407063134805604772468632540992931513851104147521658939515149840827371032233752670296941817672401729679608116012134066086470621700692041689023196835471493481202200119109134894780552937140820528434467955715382713826381074985242617972860961802546025018128895538373531108963558135939159610008277603008394553107682885991663017562551658769668916733981622127081469062751758765429904286666248171087575789510369150477519534701420112408766612267621216490246047132472512363848705672354007552851196169194450802370875351023693519552198947685131056078279677822230778736522308272954610484272547479625556753696876374079609458974639898149778342735546953997814849226236557442528581710114809592738012573852553140110956338597604774780379988638352182625162318439977527088526644800928119380861372539636223330280749361549533412182216886885166006037533163841934813700934722200379965829455789436922598075639077804793908287492803476066992215504900018392959051937375871742216306982654624076451754406615061879212659387541268165202893700784234505799173199854527444710478486526377381608856704155046756252143659947942549323190825261199833479630204534215045040751706542607177922280471088376137999912764544457676693154119141957983894509707818582298275890303741300458138191980149198557855768855231812710962218205931615748978932320184779740228797979341359929876232394286268033304203210531759455305771547577685609928754733371065116823075903465486459085354032102912938289986533305265336806898507526394645558768796555439249242431941826854832608941624259054848027855076635956320838610341939465385060106286889008429635465585588666050575595704534234049955039199313791233618341338937753935608838522684748298139981486373270427629528464409394008669996738211353325238615975769286006685037064654624824787388283873572598841042360368503585156208785120440723546562122214929142924622198913651744272720740703181479201406345535116187739294831366849298436120596303787304654988956086693931554200721292314130156028664128293631313214878351267040585529259620931686879957717205586435020832260946538322957959959591585959509572377204195809731967753754079614536264499351329889025996658900200008319719174416488319460913911043739904078769461705849253851844881906328588088412715166908925835066191636639409302789908165901910337390799001345496621583175138883654280135895548885186364006042997701705655954004731991255887452507581467783050386707021129147881537369417530334574075139827812869664375575185266645489744611763000687350985213161215623406851995960849761845408429173838389148796610280087207928303098733451491696676495725782302368301482829294456172667082941059665352897229635409997982025133248161299576458903032760745001760491955689064514854348101118928501341585014201377647039806786237121535358664622115485962907852239924440370908)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [11463808176851249191754666141379103770266609574,11463808176851249191754666141577380901126711208,11463808176851249191754666141505323307088783274,1904751845872339547292053081107546227578495265306881961699061060408138841144764342,11463808176851249191754666141379088377103820737,3090527075154910699366330261526649682846111312224858898397166039428423961509930951,6302295194520767940522589069459636612644650410280475731913,1536052952131851664902134616660415543472160817366956152880868064936335428133327736645629028351]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6982034641612696681191538725607450805048573154298187448119469435425506830886890134610445859077454763313536694413585120127535051329195871575618131721504647260956356428594907671658199745804968815831598841208628938197355472125856453665652727036621535802588069880570077011359109749724153388176691069637214573758141513639145928009492773803237137198748113672654741987240534065868365349130726776823582015333177311607687845947665436178959695467955182021669164590296692493165421095134868208793892264244185448556634246601033750059167260180941345285817860053549844285104349239139148851913205964919464650728889004750590123179402754922201134589734023821920240933787903576171510428787006460794207116479453848163520167561864184138755878292670764368257061802174766289418910294114905524714548918718469985352743325054142556983317454579120468958309733278228036485436673698194867859137087071510319074132242245564308577162988487967394075896508192270924895142215909688353590877969036774255384523108044887710003367111242752126470559601447491387265849396320375713768945066662495753847822489251440798251392593633750200908818953926444288484901145827456276917398986454506425142701454666428592889700283816056186413609138216401536325790229263832780570267600680668663421219235928181697305016437455360233092140386936671729680854544199136043674439442716750025741745044671052367588825090142900418887727420913326036210711154805846840761078730008158873750654593566757652958558229107067329128996607874942156209935649855016821620275855329430802271879697719274364689065348004576344807231548605708436913790029353283853461585977751735478769826362898929809556911241286522310099199095236783926420309166296309158783406199593427683514081303844836789917913664215280599807551199516149723930260186100933376858529102619164219277413771659420006944868663075772890111835315548917992186467795766919524103930214009635852555781425264987622043597469767344697625314135436140800050842768320534912563211347212750873053579080702781166354745466250988590955464120592491835097592402563085029630934650115951553898478210185418975119157819255931580718872937545209854790403736809320251308677776188966979035701235002063341405125193569306335607719475034526200412979488816865929368890895215326774525586150567869523157150805728973955813903154136081640783282254994135809278803440254981404583553451829843644874397192681211658402911911117065397200772950712382108690121361713186243599816666278497542981345695998683803253324916859496273135193822306068277239188695045259119987241020301036951077490434342520016931636873815095420191009343887514674525029645695316875890546344384041712501999486232692329387364788070267525098537351359055684205389948586957772566636114734148580799044979134572526969832951919673694)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1399390646588287254852864519211312351586416]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 113 s12 10240 (Replay.Compact.unpack 113 10240 63200381934443304742869248394556696848898881001438460943956489768311390333317714238827608217625861911369439725418197663364307173831281045357238987921840836384411525486084532179176396617819265643499124187317437316649352629202623004336600571865671905002370844903297274222657730712957136996324181071762057936388587251741501065420838693884352036668977364231625894171239379056071439664855502745128758749344264664492174484527289414017994184944608040190562535641066263167958106117213024320527932989479064864841631108625896036651572498823828967532636182993824144160631433090260352891921727226461)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194107793130752658267430130820438066866534818573918358470656 := by
  have h := step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))) 10352
  rw [show get s13 10352 = 231584178528552284194107793130752658267430130820438066866534818573918358470656 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit3 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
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
  have bit8 : assign z 93 = false := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194107793130752658267430130820438066866534818573918358470656 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=186 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194107793130752658267430130820438066866534818573918358470656 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194107793130752658267430130820438066866534818573918358470656 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194107793130752658267430130820438066866534818573918358470656 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=186 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
