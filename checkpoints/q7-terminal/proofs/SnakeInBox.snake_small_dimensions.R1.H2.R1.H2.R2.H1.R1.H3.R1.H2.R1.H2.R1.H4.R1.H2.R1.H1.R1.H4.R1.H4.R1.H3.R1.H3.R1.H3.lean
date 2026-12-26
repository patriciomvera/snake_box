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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 37933755179011) (leaf 20342374440963))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))) (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 7231862348606289805445)) (.fork (leaf 1105927) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 22541666164741) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)) (.fork (leaf 84122371432581) (leaf 110510650499205))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000834017453136196747268))))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 81605370723237347941498886) (leaf 96217938927759))) (.fork (.fork (leaf 7600842271574514024582) (leaf 1187857)) (.fork (leaf 44532435656713) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 12645793161219)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 82814444134824463330082835)) (.fork (leaf 85222151577731) (leaf 116008477155459))) (.fork (.fork (leaf 85222285795459) (leaf 116008611373187)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 46730922074131)) (.fork (leaf 29139004465171) (leaf 46732801122323))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801187861)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (leaf 99516071190675))) (.fork (.fork (leaf 117108257235091) (leaf 99516339626131)) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (leaf 117108257235077))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822230218758660702340)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140563)) (.fork (leaf 47830836387863) (leaf 47830836371475))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 87421443301523)) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782210711) (.fork (leaf 7895918115861830975622) (leaf 1253401)))) (.fork (.fork (leaf 48929945329673) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715631349911) (leaf 119309428007063))) (.fork (.fork (leaf 101715631349909) (leaf 6789122479188201341064)) (.fork (leaf 7969714099905612644488) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))))) (.fork (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 85232590957988797898440714))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339)))))) (.fork (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 1286173) (leaf 88521223397525))) (.fork (.fork (leaf 88521223397517) (leaf 103914654638235)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 121506840682637) (leaf 103914386137229))) (.fork (.fork (leaf 121506572181645) (leaf 6936696433977169445004)) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (leaf 34636831121435))) (.fork (.fork (leaf 52229017165851) (leaf 34636831121431)) (.fork (leaf 52229017165839) (.fork (leaf 52231030448159) (leaf 52228882882575))))) (.fork (.fork (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358)) (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 86441664369572064459407374) (leaf 122606218076311)) (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918)))))) (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))) (.fork (.fork (leaf 35736342749213) (leaf 18144022437905)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 53330676293657)) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 123705863954585) (leaf 123705863954577)) (.fork (leaf 88521223381137) (.fork (leaf 123705863938201) (leaf 123705863938193)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123705863905425) (leaf 1335331)) (.fork (leaf 21442960056323) (leaf 23641983311875))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 8338730055520019054755) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 55528088969251))) (.fork (.fork (leaf 55528894275619) (leaf 29139809902597)) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))))) (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413499013))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))))) (.fork (.fork (.fork (leaf 8412526037914533249156) (leaf 1368103)) (.fork (leaf 25841275035683) (leaf 56627600613411))) (.fork (.fork (leaf 56628003282983) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (.fork (leaf 127005338427555) (leaf 127005875298467)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 26940786647049) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (.fork (leaf 102815948431523) (leaf 129205167038635)))))) (.fork (.fork (.fork (.fork (leaf 102816082649251) (leaf 129204361715875)) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 97318390292645)) (.fork (leaf 97318390292621) (.fork (leaf 130304007577771) (leaf 95119232770189))))) (.fork (.fork (.fork (leaf 130303739125925) (leaf 130303739125901)) (.fork (leaf 130304812916909) (.fork (leaf 103915460010125) (leaf 6936768500368374268044)))) (.fork (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180)) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 97318524477583) (.fork (leaf 131404458762415) (leaf 96218744414351))))) (.fork (.fork (.fork (leaf 131403384971431) (leaf 7010555477762724118670)) (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 35737416622121) (.fork (leaf 26941189333009) (leaf 62125695688745)))))) (.fork (.fork (.fork (.fork (leaf 35737416622097) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416572945))) (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 8855301943827497320616)) (.fork (leaf 8855301943827497287824) (leaf 8855301943827363070096))) (.fork (.fork (leaf 1466419) (leaf 63225878454323)) (.fork (leaf 63225475784739) (.fork (leaf 63225475784723) (leaf 133602945179827)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133603213615283) (leaf 133602810945699)) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (.fork (leaf 133603213598867) (leaf 1482805))))) (.fork (.fork (.fork (leaf 33538661834773) (leaf 29140480991253)) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 101716973625493) (leaf 6936804533563976614036)))))) (.fork (.fork (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012))) (.fork (.fork (leaf 9002857885867424645268) (leaf 1499191)) (.fork (leaf 105015777091751) (.fork (leaf 105015777091735) (leaf 101717107859607))))) (.fork (.fork (.fork (leaf 105015642742935) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 31339638497305)) (.fork (leaf 66524279119913) (leaf 66524279119897))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 66524279021593) (leaf 101717107974297))))) (.fork (.fork (.fork (leaf 136901614297269) (leaf 136901614297241)) (.fork (leaf 136901614280857) (leaf 9150449853405299277976))) (.fork (.fork (leaf 1531963) (leaf 94905178124558541550665770)) (.fork (leaf 94905178124558541550665754) (.fork (leaf 105016045559963) (leaf 103916399583387)))))) (.fork (.fork (.fork (.fork (leaf 105015911276699) (leaf 105015911211163)) (.fork (leaf 138001528610987) (leaf 138001528610971))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))))) (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349))) (.fork (.fork (leaf 35738222026805) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 95507501207548606221221916) (leaf 95509714816837451367415836)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103916399665325) (leaf 103916399665309)) (.fork (leaf 139100906021045) (leaf 103916399599773))) (.fork (.fork (leaf 139100906021037) (leaf 139100906021021)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971869) (leaf 139100905906333))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244511)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 69823216607263)) (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551)))))) (.fork (.fork (.fork (.fork (leaf 105015911243935) (leaf 140200551866543)) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (.fork (leaf 140200551833775) (leaf 140200551833759)) (.fork (leaf 35738221944865) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))))) (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893)))) (.fork (.fork (leaf 55531042054213) (leaf 55531042086981)) (.fork (leaf 55531042021381) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (.fork (leaf 14430052551) (leaf 15503794375)))))) (.fork (.fork (.fork (.fork (leaf 13490512007) (leaf 14430101703)) (.fork (leaf 15503843527) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (.fork (leaf 1646665) (leaf 44535120453701))))) (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933703852103) (leaf 57729796874311))) (.fork (.fork (leaf 44535120453641) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 128106595147973) (leaf 110514274869385)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128106595147913))) (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (.fork (leaf 7181279307) (leaf 817072465783336024931681452042))))) (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 59928820162635))) (.fork (.fork (leaf 44535388921869) (leaf 51132458688581)) (.fork (leaf 59929625469003) (.fork (leaf 121510062301387) (leaf 130306155323595))))) (.fork (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (.fork (leaf 130306960629963) (leaf 121509793849485)))) (.fork (.fork (leaf 130305886871693) (leaf 8707854109071898083468)) (.fork (leaf 1695823) (.fork (leaf 44535523139655) (leaf 52232104534087)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 114912858300615) (leaf 122609439695047))) (.fork (.fork (leaf 131405532717255) (leaf 113813078204559)) (.fork (leaf 1712209) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 132506252353681) (leaf 8855378520966094717072)) (.fork (leaf 63227757764691) (.fork (leaf 63228026200147) (leaf 63227623530515)))))) (.fork (.fork (.fork (.fork (leaf 133605092925651) (leaf 133605361361107)) (.fork (leaf 133604958691475) (leaf 133605361377491))) (.fork (.fork (leaf 133605092909203) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (.fork (leaf 1744981) (leaf 51132995625029))))) (.fork (.fork (.fork (leaf 51133264076869) (leaf 51133264076821)) (.fork (leaf 51132995510293) (leaf 102762974726248130400632900))) (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 9003002018649834406084)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036)) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 52232641372183) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526963769429)) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 9150562459341049888920)) (.fork (leaf 1794139) (leaf 52233044189259))) (.fork (.fork (leaf 51133398212635) (leaf 67626341195851)) (.fork (leaf 104576584825608357357961242) (.fork (leaf 121510733373595) (leaf 122610245066955))))) (.fork (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (.fork (leaf 68725718605909) (leaf 68725718605853)) (.fork (leaf 68725987057749) (.fork (leaf 68725718556749) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 105181121531399715726917660)) (.fork (leaf 123709890978005) (leaf 123709890977949))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 123709890928845) (.fork (leaf 123709890928797) (leaf 139103322218701))))) (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825498701855) (.fork (leaf 69825364451359) (leaf 69825364418591)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)) (.fork (leaf 140202833862875) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 9371950412022486253726))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 141302345490653) (leaf 123710025179345))) (.fork (.fork (leaf 141302345490649) (leaf 141302345490641)) (.fork (leaf 141302345490593) (.fork (leaf 141302345474265) (leaf 141302345474209)))))) (.fork (.fork (.fork (.fork (leaf 141302345441441) (leaf 141302345375905)) (.fork (leaf 8302034753247350751392) (leaf 63228831637603))) (.fork (.fork (leaf 63229100073059) (leaf 63228697403427)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))))) (.fork (.fork (.fork (leaf 133606435217571) (leaf 8634112179769926238370)) (.fork (leaf 1876069) (leaf 107598678076773038304280644))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598382910851810972958756)) (.fork (leaf 107598678058756990325784612) (.fork (leaf 107598678076773038304034852) (leaf 128108474425541)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 130307766132933)) (.fork (leaf 128108474179749) (leaf 130307497435301))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076))))) (.fork (.fork (.fork (leaf 9003074085041038983332) (leaf 1892455)) (.fork (leaf 61029942616135) (leaf 61029808136231))) (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 66527500755045) (leaf 66528037642343)) (.fork (leaf 62129454243881) (.fork (leaf 66527500754985) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66528037642313))) (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404901) (leaf 136904835916005)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052579047833768)) (.fork (leaf 9150666052578913616040) (.fork (leaf 1925227) (leaf 61030211084363))))) (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 62129722712165)) (.fork (leaf 68727060930667) (leaf 68726792478821))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 68726792429645) (leaf 132507057873069))))) (.fork (.fork (.fork (leaf 139104127639781) (leaf 130307900350637)) (.fork (leaf 139104127639725) (.fork (leaf 132507057627309) (leaf 139104127590605)))) (.fork (.fork (leaf 139104127590573) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 9298240007368016167116) (leaf 9298240007368015970476)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574827)) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192090799) (.fork (leaf 131407411994799) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372026984762097385646))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856946225) (leaf 62129856913457)))))) (.fork (.fork (.fork (.fork (leaf 70926084202545) (leaf 62129722695761)) (.fork (leaf 62129722695729) (leaf 111225898279995991999184976))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 141303419363561))))) (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679267) (leaf 7852679251)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))))) (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747)))))) (.fork (.fork (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309182643))) (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 9298276040562678857908) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (leaf 69826975260775))) (.fork (.fork (leaf 69826975260759) (leaf 136905775538407)) (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735)))))) (.fork (.fork (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 141303956185305)) (.fork (leaf 141303956185273) (leaf 141303956054201))) (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 140204713140467))) (.fork (.fork (leaf 139105067229419) (leaf 139105067229371)) (.fork (leaf 140204578857195) (.fork (leaf 140204578857179) (leaf 140204578857147))))) (.fork (.fork (.fork (leaf 138005018665147) (leaf 138005018534075)) (.fork (leaf 2072701) (leaf 68726792364093))) (.fork (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 141304224719069) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 141304358887615))))) (.fork (.fork (.fork (leaf 141304358756543) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (.fork (leaf 70927023841401) (leaf 70927023841393)))) (.fork (.fork (leaf 70927023841345) (leaf 70927023808625)) (.fork (leaf 70927023808577) (.fork (leaf 70927023743073) (leaf 70927023743041)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 70926889590897) (leaf 70926889590849)) (.fork (leaf 70926889525313) (leaf 70926621089889))) (.fork (.fork (leaf 70926621089857) (leaf 141304359002361)) (.fork (leaf 141304359002337) (.fork (leaf 141304358969569) (leaf 141304358904033))))) (.fork (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))))) (.fork (.fork (.fork (.fork (leaf 3252619) (leaf 3260675)) (.fork (leaf 3285391) (leaf 3293443))) (.fork (.fork (leaf 3326211) (leaf 3350935)) (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3383707) (leaf 3178761))) (.fork (.fork (leaf 3227913) (leaf 3178765)) (.fork (leaf 3211535) (.fork (leaf 3244303) (leaf 3457297)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490065) (leaf 3358995)) (.fork (leaf 3490067) (leaf 3178773))) (.fork (.fork (leaf 3195157) (leaf 3277077)) (.fork (leaf 3211543) (.fork (leaf 3424537) (leaf 3490073))))) (.fork (.fork (.fork (leaf 3522841) (leaf 3277083)) (.fork (leaf 3359007) (leaf 3490079))) (.fork (.fork (leaf 3522847) (leaf 3211559)) (.fork (leaf 3227943) (.fork (leaf 3309863) (leaf 3326247)))))) (.fork (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3244331)) (.fork (leaf 3326251) (.fork (leaf 3359023) (leaf 3408175))))) (.fork (.fork (.fork (leaf 3457327) (leaf 3506479)) (.fork (leaf 3522863) (.fork (leaf 3391797) (leaf 3424565)))) (.fork (.fork (leaf 3473717) (leaf 3506485)) (.fork (leaf 3522869) (.fork (leaf 3391803) (leaf 3178813)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3195197) (leaf 3244349)) (.fork (leaf 3277117) (leaf 3326269))) (.fork (.fork (leaf 3350935) (leaf 3375425)) (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))))) (.fork (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3195205) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3260753) (.fork (leaf 3391829) (leaf 3473749))))) (.fork (.fork (.fork (leaf 3539285) (leaf 3359063)) (.fork (leaf 3539287) (leaf 3211609))) (.fork (.fork (leaf 3359067) (leaf 3178845)) (.fork (leaf 3277149) (.fork (leaf 3211615) (leaf 3244383)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3514795)) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3391851) (.fork (leaf 3285391) (leaf 3375473))))) (.fork (.fork (.fork (leaf 3408241) (leaf 3441009)) (.fork (leaf 3457393) (leaf 3482023))) (.fork (.fork (leaf 3539313) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))))) (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))) (.fork (.fork (leaf 3187075) (leaf 3219847)) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))))) (.fork (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (leaf 3473791)) (.fork (leaf 3539327) (.fork (leaf 67) (leaf 195)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90119) (leaf 1105931)) (.fork (leaf 1138823) (leaf 9663807495))) (.fork (.fork (leaf 9664782352) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10603446279) (leaf 10604306462))))) (.fork (.fork (.fork (leaf 11543085063) (leaf 11543830572)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 12080021511) (leaf 12080701492)) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 1695751)))))) (.fork (.fork (.fork (.fork (leaf 1105999) (leaf 1695879)) (.fork (leaf 14227767303) (leaf 14228185172))) (.fork (.fork (leaf 15301640199) (leaf 15301927012)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543))))) (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 9664815120) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 10603446283) (leaf 10604339230)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (leaf 11678081070))) (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12885426187) (.fork (leaf 12886040640) (leaf 1695755))))) (.fork (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (leaf 14228217940))) (.fork (.fork (leaf 15301640203) (leaf 15301959780)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547)))))) (.fork (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 105562780467216))))) (.fork (.fork (.fork (leaf 13892714512) (leaf 116557896908816)) (.fork (leaf 125353990062096) (.fork (leaf 136349106503696) (leaf 138548129792016)))) (.fork (.fork (leaf 139647641436176) (leaf 86871619387416)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 105563317338136) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 125354526933016) (leaf 136349643374616)) (.fork (leaf 138548666662936) (.fork (leaf 139648178307096) (leaf 94568603549726))))) (.fork (.fork (.fork (leaf 95668115193886) (leaf 98966650126366)) (.fork (leaf 105563719991326) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 125354929586206) (.fork (leaf 136350046027806) (leaf 138549069316126)))))) (.fork (.fork (.fork (.fork (leaf 139648580960286) (leaf 95669054717996)) (.fork (leaf 98967589650476) (leaf 105564659515436))) (.fork (.fork (leaf 11543371820) (leaf 13892943916)) (.fork (leaf 116559775957036) (.fork (leaf 125355869110316) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 138550008840236) (leaf 139649520484396)) (.fork (leaf 98967723868206) (leaf 105564793733166))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 125356003328046) (leaf 136351119769646)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550143057966) (leaf 139649654702126)) (.fork (leaf 105565196386356) (leaf 12080242740))) (.fork (.fork (leaf 13893009460) (leaf 116560312827956)) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156))))) (.fork (.fork (.fork (leaf 139650057355316) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 125357211287616) (leaf 136352327729216)) (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 14227767375)))))) (.fork (.fork (.fork (.fork (leaf 14228774996) (leaf 15301640271)) (.fork (leaf 15302516836) (leaf 16643981391))) (.fork (.fork (leaf 16644694136) (leaf 16912449615)) (.fork (leaf 16913129596) (.fork (leaf 17046683727) (leaf 17047347326))))) (.fork (.fork (.fork (leaf 125358553464916) (leaf 136353669906516)) (.fork (leaf 138552693194836) (.fork (leaf 139652204838996) (leaf 136354743648356)))) (.fork (.fork (leaf 138553766936676) (leaf 139653278580836)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 3, 17] (by decide))⟩,⟨(m.upC 1 0 [0, 3, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.sepC 2 (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩,⟨(m.upC 7 0 [3, 15, 39] (by decide)),⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 0 [8, 13, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.upC 10 0 [8, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩⟩,⟨⟨(m.upC 11 0 [9, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 3] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 9] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 9, 5] (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 5, 45] (by decide)),(m.upC 13 1 [9, 5, 29] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 30] (by decide))⟩⟩,⟨⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 0 [15, 10, 30] (by decide))⟩,⟨(m.upC 14 0 [15, 6, 46] (by decide)),⟨(m.upC 14 0 [15, 30, 46] (by decide)),(m.upC 14 0 [10, 6, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 31] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 18, 0] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 22, 50] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 16, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 5] (by decide)),⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [23, 30, 54] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide)),(m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 25 0 [24, 29, 9] (by decide)),(m.upC 25 0 [24, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩,⟨(m.upC 26 1 [27, 30, 18] (by decide)),⟨(m.upC 26 1 [27, 30, 10] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 0 [31, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩,⟨⟨(m.sepC 28 (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 30, 12] (by decide)),(m.upC 28 1 [29, 20, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [30, 24, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [30, 20, 60] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 25, 61] (by decide)),⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 13, 61] (by decide)),(m.upC 29 1 [21, 13, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩,⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩⟩,⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 52] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩,⟨(m.sepC 38 (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),⟨(m.upC 39 0 [37, 55, 7] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 40 0 [41, 42, 56] (by decide)),⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 45, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 60] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 45 1 [41, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [37, 61, 13] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 47 (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩,⟨(m.upC 47 1 [46, 45, 63] (by decide)),(m.upC 47 1 [46, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [46, 43, 63] (by decide)),(m.upC 47 1 [46, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.upC 47 1 [39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩,⟨(m.sepC 49 (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [51, 33, 17] (by decide)),(m.upC 49 1 [53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 19] (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 19] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [59, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 61, 21] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 21] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [52, 50, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 53, 23] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.upC 55 0 [53, 51, 39] (by decide))⟩,⟨(m.upC 55 0 [53, 51, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩,⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),(m.upC 59 1 [63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩,⟨(m.sepC 61 (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 1 [63, 57, 45] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.upC 62 1 [63, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 31] (by decide)),⟨(m.upC 63 0 [62, 55, 47] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩,⟨(m.upC 63 0 [61, 55, 31] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.upC 63 1 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 1 [62, 61, 47] (by decide)),⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 2 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 6 1 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 8 0 (by decide))⟩,⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩⟩,⟨⟨(m.bitC 9 1 (by decide)),(m.bitC 9 3 (by decide))⟩,⟨(m.bitC 10 1 (by decide)),⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 11 5 (by decide)),(m.bitC 12 3 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 4 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 18 1 (by decide))⟩,⟨(m.bitC 18 2 (by decide)),⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 20 2 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 22 4 (by decide))⟩,⟨(m.bitC 22 5 (by decide)),⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 28 1 (by decide)),(m.bitC 29 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 29 1 (by decide)),(m.bitC 29 2 (by decide))⟩,⟨(m.bitC 29 3 (by decide)),(m.bitC 29 5 (by decide))⟩⟩,⟨⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩,⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 1 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 3 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 5 (by decide)),(m.bitC 42 0 (by decide))⟩,⟨(m.bitC 42 5 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 45 0 (by decide))⟩,⟨(m.bitC 45 3 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.conC 3 (by decide)),(m.bitC 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),(m.bitC 62 3 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 7 0 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 21 0 (by decide)),(m.pairC 2 1 21 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 25 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 38 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩,⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 0 14 0 (by decide)),(m.pairC 4 1 14 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 21 0 (by decide)),(m.pairC 4 1 21 0 (by decide))⟩,⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),(m.pairC 4 1 25 0 (by decide))⟩,⟨(m.pairC 4 0 31 0 (by decide)),⟨(m.pairC 4 1 31 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 21 0 (by decide))⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩,⟨(m.pairC 7 0 49 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩,⟨(m.pairC 11 0 21 0 (by decide)),⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩,⟨(m.pairC 11 0 61 0 (by decide)),⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩,⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 49 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩,⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 38 0 (by decide)),(m.pairC 21 0 38 1 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 61 0 (by decide)),(m.pairC 21 0 62 0 (by decide))⟩,⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 38 1 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩,⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩,⟨(m.pairC 38 1 61 0 (by decide)),⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,46181904453646,81366276542479,151735020720144,81369497767953,310099059052562,327691245096979,362875617185812,433244361363477,327692318838806,362876690927639,433245435105304,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,340888606314528,464033908625441,340889143185442,464034445496355,464035519238180,85771840229413,94567933251622,367281180872743,376077273894952,499222576205865,376077810765866,499224186818603,19596021804,23354118189,27649085486,55572729904,57720213553,62015180850,53959954483,57720410164,62015377461,62015639606,57718050871,62013018168,178140481753146,230917039886395,160547220000828,195734815412285,230919187501118,178140479787071,230921334984768,195732665831489,442056560644163,459649820430404,477242006474822,512426378563655,28725121096,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,63089119311,63089512528,63086891089,34536232497912903700563,178141555494996,204530908565589,239715280654422,178141553659991,204529834561624,239718501879897,486040249208922,521224621297755,486039175204956,521223547293789,450852653797470,521227842523231,486039173369952,521223545458785,21745864803,25503961189,29798928487,21206896745,56109797483,59867893869,64162861167,55570829425,32174977212080062009458,208931102888051,208930563919988,477245765030005,490439906529398,472846644777079,490439904563320,543216462696569,208932176760954,204533591281787,270505364787324,486042931925117,490440980271230,490440978436223,481642737930368,34536448719079703908481,244119770468482,244119231500419,525629111111812,543221297156229,512434432610438,525628574109831,508035312357512,543222907768969,525628572143754,244120844341387,239722258862220,244120305373325,525630184984718,521231599505551,525629647851664,525629646016657,552017925083282,31947657363,33021399188,31410196629,31409672342,31408623767,33021464728,31947067545,31946543258,31945494683,33020809372,33020285085,33019236510,26577834143,26576785568,22281818273,66311590050,67385331875,65774129316,65773605029,65772556454,67385397415,66311000232,66310475945,66309427370,67384742059,67384217772,67383169197,60941766830,56645750959,302267762492004626020765872,274910391472305,266113224183986,266113223659699,266113222611124,274909317206197,274909316681910,274909315633335,257312835670200,257312834621625,257308539654330,556419732115643,547622564827324,547622564303037,547622563254462,556418657849535,556418657325248,556418656276673,538822176313538,538822175264963,538817880297668,279308438048965,266113761120454,266113760596167,279307900653768,279307900129481,547623100190924,560817240772814,560817239724239,543220758712528,543216463745233,279309511921874,274910928015571,274910927491284,274910926442709,279308974526678,279308974002391,560818852565208,556420268658905,556420267086042,560818315170011,560818314645724,560818313597149,552017925607646,552013630640351,218839483159155665702949090,30507002302834934255472677865918693,2317670402008590994683928187112,295012731564574974149791978,2416686261896018120986900336875,2505885644570463920013420826860,2525699939344351588941450088686,218841106616742743149580529,2476109802223759511185823535348,295005647204103767823323383,3367337155829698736959615799544,251482546378130106297258234,30506011840789485172599468301488379,25962752021863695240977312612389116,311907879299243541086212350,23909610725211147211007,2416152833,4026765571,6174249220,10469216517,36780085511,38390698249,40538181899,44833149197,3490025743,4026896657,7248122131,11543089429,37853958423,38390829337,41612054811,45907022109,129756600832286,116561923903775,116561923379488,402469848453409,411265941475618,398071264547107,398071264022820,411266478346533,402469311058214,402469310533927,411265404080424,411265403556137,391706724319651455163306282,31289353326164871090475,394124871286943072905269548,33945864629959086248237,191337842970926,200133935993135,186939257491760,472847183614257,481643276636466,468448598135091,481643813507380,472846644646197,481642737668406,226526510551351,235322603573560,222127925072185,508035851194682,516831944216891,503637265715516,516831405248829,2525699939344351588937154597183,93181881081063554290827707446968378520659747344712,257527913381994995692802378,2079965361398734984301899256140,3179184782133857213496648733007,111947714896,86177911122,111947911507,110876397908,3050432971794649084212494340437,658865096222756303902982649870322852565335,461828554846755158853521753,473913975381508598435877210,494455678061052546466845020,2060145022143449308805405741405,2476177510334592010144664064350,113021456735,116243075425,301056917940763964056211811,291385511383846930658562407,36750364204313750999401,461828554846805749273661803,295010370147117758516138349,85080409585223917500413821525277938030,3060342529211794655077981491567,102823137649,30830500685095895032031022117589363,102286266740,113023684981,28042366043830084112760,30550979072081988686203,102284431740,3773395991840173693419877044605,696981374102783336584288512231770890441086,30551231273664879989121,110337495426,478750269027835068952154499,484784271504135513069195654,272040926355635695628194183,3819501137640591753,232141652212086051597980042,232141651671449567822745995,232141652212086035491459469,308304126367774272855937422,2198811231504886504404969623951,27747218134252147839377,470287788290532664729211288,105505984922,470277161668759962972721563,67797605706495997883648211980384342431,24015571433298488652639064568369571,105505788324,70456386216624327301416111297609929125,461828407236833154376339878,3763492480381354750471275680167,111948763562,2060125676083438264403349377451,28883300220580992939598538756723117,102286004655,3773395998924588214412358717872,111950074289,4129922732009881355041239863730,3793203041324257920268678074803,102284038580,3525797111177821447951515521463,37634727005355653271992,301050276302176920407773625,114095002042,102820712892,112487010749,2228539926482603772240298643902,284125610047548079492993472,3723878399419406515654096589249,1881880445346907620353327534530,33208120860027728302531,37930991895589754737092,165507466301828424719526007485348647365,302259054529800367040696774,297430878405763610013012423,3050428136091370625695795515851,24502408684908899884795727566016972,2436495720376259463441191571917,36749283289814641971665,1355828521284892002967007269873095306056146,114094805459,101209903572,3733752895034952956849879781845,696981374102783336584288512231770889916887,207959003208440487017451993,3763492480381408740881655828954,302266581756288516842918363,3525793483219698919142050632156,36602664210315653419486,146230333512926434292435829352474808801,101212262882,29856974740725743986936144111047140,244588337076039802588686110225809773029,3793203039553154298817187156454,2357267558304590876233798455783,308312391481982579375968744,301058836456188620449812970,84416119848346442007584596206913098223,30550654603972886172144,250274653576205597506572787,4594126867935236599,250271259014801328384217593,24989077542822864908519858592584186,70456386216624323759461067773664432638,3729391757939380735]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 76581856316064353415672735557476708402335246582788464703354019172643164652719590081684826225771824433109274747651130630870825752611373520915043471625884206579218053239673666492563558095489923795366876308721071075965629360501571028990801317822704526894833051780144820432792170218917015921051164635152255619200603753417641955500560507072660786174851080005795156125433698690521487382444063914812478637924985427873602380732645859097044476735835312167028450410951840158665510206461382567036948175054711550432223602669475337245961212539991010798511632254733656658837565773194131617344825001663636270304166261793667687216740976766586619911594073716347079137313957137894666748883082188240275912351644582757010941994567615868847116715189522916210343221055511721024370209360028004314603227140074147322426754259359961748443185697416490643326647103198175285353257358874099806058700785902609661923821483466519346857913328223759809920637843705565382775791407495243627953004424188599454623068060408017702677936273461409192701027927478882561609783798179179819590647231996222853257516976704042757102514560947858192026537953655715331152091487714819828100397882421315929766543275857170011009651525970826100102602185743868142167522830863258356218022437114186990244056262412559988760746441498765702728104275706782845545422938645018296820190116258767580411396627803284342409087717148480184560234567544770071538236045405008318808528898679828436376301890298155371468886333529275367860133120885837754563851416461999644229520995518366451652098607506401852795766530151938101077168616614551070861643928403316315459755890048666702348434513323413386371838902447684874392275619308919933388625280177383877241203737742972222644642141118916677594361433116608186510961236049384069399111445945335477114505189561352361526361828185773761840417973459763742750123890599862722483735877048063887737868714045428842283512136236541208769604101476031403832891867878641583180378542467036048395381769462456571462790453899432253812401250455413820570968230483919851140424112915033652633486082297168156006521514928757700049323361024361719602587553763718005638076059203307621557327155525439658322241450433725511081696236490270203005363971350092762785960676312033765438189990824477418314149483425615625430924704299210226449964527958052648208234310961020103697227016403434577603462400332064884000295847748103708761500497358475373152864981664280601800630761595929351983307451991062515440876362437763557576914565949221381887004926254794611646944561045712984146379873296102724609433085529704977075504665111502866992172919979832883666494166897214993927242772879636115431572411917679791067824579302470935620065823030701310662469965432223316713551342356900522765856886514022404071723866174970639179680831350175305085942192198496482699650150692827095313881710636537155482313340176269786449555130253976782829472278999821484759227624434372469796574972032330455131658633998868417975998700918440979546197522970889296178706701881715112913382398601825168380282000982779311168729312651576666551316972428895344259279392795482737173687410297073574001415891782306674705641065251988822298167315409918522237991747646332748690696486397150427879737756058514713145269932640241329563575496653689341344705509096949223001469107672684816893285229443639183616015690360932510957028394249569539579264500459132475708173502822527253023237926732520432266993572891343823677871524680889732959640838244998766074757200860457197525112934648335114519132980609602835221348959200664622560076457768552726615284693208970474079595059941315297061537888212359552211699283918287589218383990034028598637203015730500574362374172942594834367914908815028313078118313694703868700622667136636673214647691542549463206718332823798515778621461250936594136254699161815933757633012117061829632211774952841077483802912869654175683022659173877289597159297303422301296563091079740894112042249583690173465164189579667186481136396597660031454169835719694858884277018679959315708532606020764666241914010978628307120643407025846697678139493795392088160014600379184301702238833212959450333748960461356226346392378401616683762005618079584853588152562333061944970151010808413414728559581573100358875096220677089833395123876629655707397896117014246953500847466158185269048790846715399611358160361686744649334617418905505502329757189975700668267993595013634877500314725598345499346939484894733559790051454683818491906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30551177281039104840192,372358007887384040822149635,43204940494870398008804077117526118917,461828554846790351815905799,3050356800613450062417428124168,37635916008439206875660,30992789678531565876414272769593869,30992789678531565930457468298039822,479948568225676996370371088,3733781910583041524623105069588,250273620792726850219020822,16795578380566678380604088841638423,250275687080264684822008348,101210690077,272041074794391584348344862,250275244286140389312664095,479958604479581744309408289,70457359891139638563532955323616924196,110873776689,86177714738,301055737186998254549373492,696975387951878086046353748768250269405753,631607277945756658586032111525664624611899,30551213318640804172348,2050237872838043883944055116351,2050240292608198742399634641473,115168023106,3733781910583005487027845075523,116242682436,3773381483992360453135567295045,23204007592447390939370031166296646,1938453072505124126963317885607733932200519,696982703574227489305465605738508566008394,3733752895034952956850417570379,308312981777792938081489484,37635861965243678429774,30506011848043778176258150432543311,302259497341767518455140944,24502240263406274219370601326875217,3733752895034952956850416652882,30506011848043778176258149627236947,22717170333583424789525594194350676,3783299521304960605267365433942,455783925748717205942375000,2416735828444972180940004954713,295005647204108173386584666,114097164891,4209150892753042071183292895836,31073919316944844212372974356173406,29856974740725743986936139279012448,37635771961429442105954,2047375332365407694500056957029573159162467,253228318989209752806616308309103350377,696978715322273227601225813210044405650026,691534197451419366315262964140858274222700,195868859424670205243167341,3724034350850136802817633686127,2773151319101256880726643184240,3733781919733707576651456385649,3723878398533908723922275439219,3723878398533908688737902826102,30586745259800272914017127693324922,29856974740725743914825768682164860,3763492480676610742045980365437,297422908529501671078990462,22068380834827200363113491885986431,1792746345404554734455266415232,2416716485631858351272060949122,2436495720376259463445486867075,37635645825446913348235,25962752021863695313052498836361907,2050260846856375536358236918555,2337507665930509660763399033673,250275687080258054466245518,93912720999244683520335046924874679832245118997448,30551249347444802524105,102821303242,769333010425812447398584714343532257113695366170317776,2060125676673734074760981287893,3783299521305122770042350048214,301049685988345562901713879,301058541308290038167606232,3763492480381408725488492254169,2337511298759113074572677256159,6302376021408255569089205898673559563981329568314265211876,2069166696128345225447508863902661367043046,2292419178002394448254877134422637060821994,213351479155282403686396023352931914732,162184964378319173067663356096038966253,162184964378319173067609205144074097646,4169507788863406813614371509232,113021064177,86177518578,1742416541228400112156575929932876436771827,89893234586644250703609780218392406841530724422655]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2871513743261718651181659822427902456897521739390200146106402316300756450970901648893135741351265607615925337372873327484631379274438003386173342689680511653299810133117759729484011176712922815726809677999129004418475324365603027417083007163143113891285965343465421280452779342997857898594117290336975826135622198261199842706840874847721359451781155698304628102612125869332590022319601622764448668609813818767549550146416845418892579705466503275080126750844995015072214816510023940983826001163560924331241626479327653801596202615266080224251587055490280230966680290108497984564790121294006670280267586745764316247546141442589632995900254136260736252352053367324910268963476351346492037205625880706366130996423503727816946300804983447614048749170303763699152178640078286648796793915936332300948658078350924277194556986122966654999819470883287790191604765287940895654811580405416858149371421652244183392484347559688052301301199206287764465622477367644660644081823720409506734816696040958554198894378815205782799791958377178043925485843172731858917969717547897277150577669685182834902740966417634947998401270501305427837621595584241883542439982129351856827983744204265300304162864537005909195296780703622626341976209898276841553795879699410693398804259083704455170057647005346998539433223991235380146995878804670840527962338793620769433704353295186246836903464224200362702804774796647903542142313809519499876301690387365078090181101875568582831019638431761182068208670050707003698618688718435544980660253770818412497978731101921966290640700974402358875712295262925735236541530120732230446689781938739373264782787700285888356072851174106258963441503108298959025238692950706872515862591345594599318231747714935656837245771807566007874048731846567637178001097417810746530776974413608163734245395002021062418254941363346056678203848340220785168947882546346801481456049287571048387480042816369799818893176155705612043720575980369484020304701265901082248529586946278793853890037239928571034158178843654143960837750398070859868139698568818652361852621049934915020131502661147065807848601435831327363901696920533732775021958819340638595163007752929144912147557662035253408591200667863374270973205904725843572743848720645706003136119418707583426108731455269087077197165717720387957345002140054459600011936351064868712239101935393607944938475748179968909748849719220678312985429844063588471861603295842730211958761085295395774487222908198327168247502048837837483597764289099575995187665008631155778268890976591971959695597326706175083017820562951527457880928330491323688583896400093243176310677949175654453076397331495074443960940180820974014113610852445124350275482621099313642437449312116714590792842273941357779903268695275483777611628571686110345676781065855332210896591620122229637774165574187183271850932292507570474246436147004567034730182244963702152454537449612794865928195990720105231856682844302061451530702544611151956529741942290295971501288070717412546602269019647633108877800103623728859515884869530923583761466149508298999375355260040104546353879871982201125598541103487860990486896105345640119105504072)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3763492480381408776077034001447,250275982228220416477336733,257527913670278155382723758,162181069680248262223133679407543293152,257527470516024240295744772,2079965361398698948907810526481,93912720999244683520335046926498786076207372080618,619647469905238524280883561028353066842138739066672639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 208802705727080929802087771770441318057990503164313198724382639547922117659946872392295881895206431366483311823417146799567016994379488988340985372009321762750392357963662516410307836888293725483422154002037385557877681017201744394352852558945644246525224995708177486205546272853260111062282817259687121957675304067494161181283526855510725042445861801318509979979742476211784588353805875972874036607461045676967582697084288067277251550832822419559252439821772677258870414048190395925906372761812656850396624242205462114272729795596368562692147619035193626308580230628573492223019286311400599791967171973923808244718801453612824229449186290031954783852121460574993926997664434891526346205191413002780418657994045359257680969624052868773909263491353224803419295855378799486271373205347826861041973188758486063460097703520665798064461658977599993947617246705805951984270169425893205973371342479064691742615755813239688740596206972991931286276113017792622665200159572672656429201358606099574128719290168646561967172834629510510205985106519484170996572995079733524691278880879655955825700509111368731533213442633563125515264325050284745486693626043110820544747457471736204368560603538987251308590896219608193203179258228050973747868110848909244278429544848989646913192460919245448382534591879779327633937827015480752369469933975087664917715162923802629057410844636030787352537133132059589426916367902778242753586978389635196890756367923380563395668223185807265115514737300865102485768705602670736761998281318476277582296462815703349950713339148138825025908723658252639234697579837078731672381069642302956714134350659592901558729480204357065836530651750914084134651582622221021001718320649471855379839318754578417937813655288030003343537081002990467055021951811407474495713509267732138275019130964662091570156594315716144851171996594529210269063647261951179198948342532409521691781499297574047115056085471953270422813564903636864289384729956647594158996423064727763703965407125423167414334603298168125419785224730827584135618761648362179149512557927400502422014803054708620610417172030369017746053363023937162143308754974105694864383332749674569286673070130861645546610377431349431610486475352993951826905890295106337477667185235935381058064129626678460877994055685271337186027204865688212561372488653419170092399620416689689345569008757204014133910465495206713903710522843880739459151840611876598254555882752084075011246559306251145577577295273138524722047306837440054135210437018850412570632068090998098028481635340288832155001863269487095318098741781399082070493461335171740506686433590819099673461250586609365442020320549340004672151729768820266421337086944118077350204876069239377198735220148944096359118637516264337114208554428042566516894604070789314639241471377692432500605153169010432629825937942910092420)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [93912854803715874704073896140808421966376407963157,305885979580639835958941232,305885979562621034839184962,114094020182,20528274693986792055417306857510488,5040561937773190946750551359486418249981302361,305894981663805400258057818,113020540507,110873253488,86177191537,295005647186089369313842830,302259497341767517918795494,6302295199636291301911173885180294500816774548952297281267,2476107384224474260752938899188,305885979634683029876971254,302259202175810550217938680,461828554846790343225612028,4169536812676645655884194387710,696967412583903376551116235834102146799360,24015403004543193405155310282774273,3723878399419406482655862363906,251480184924657299323393795,909319563442604007891782350988816753497862,372366714822651027402135303,372367305118461386107787016,93911516660992671577798917780887201933463632779017,93911516660992671577798915361411456482233262839565,3733781910583041515824864040775,769323144486851965565328843399751711293088717981652939,116241766348,6302295199636291301911173885180294501850584973759751690224,30506011840787714231125196656089073,2050260844790088236015192872947,957885354315356917071952838135399681474816197820127221,340167645526435710580013988072568766114096325658724143126091034127719633917948,3464762922563838888688818538836902998757547738588868235238497341183999]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 765236213925258542295556038344896981176494505059510688439209810663650032128451254590363334260160567261052275087678098890067270232385943573333227550000885568020134599215200449240621613457948534575880143867856300455916603089762497095690557910342477738787357922990117819771611666663287073281900098862837619497911943649547888601142182333459017783408500958877260875055395163076961206971745451624412076562179188528939942539984884878563556581369388895754460518891902901890636974486119873027788048482083457471468303342249908603336524279199525773006720974073668732764393722240223800509687527646390905992585744723205657882880554916563247330143547055127970900311470245401841538113525418907157838878102646801847425299876785760786764239616192241672765858907283534508346342614312267915950377438351598343464062584520363243536222181430756644686606937595848307428107244364637897042013993342197686951212604717879509824820497508264028627441789829559213153620154782423370782410663950454538509931177121924555174180714406623007785483053713799583436024910967865641386009476118223048734894204155733300686698744878862644569686069419825135389650721910880960366360262523349924066909695159132133488394065307736039500479435605660257800345749149869592220951480603883035116704234643048048815861738492129609936917204706865489373193719030499830951107732522603517233661145543315956451489242683813247576650938258996981296879608479513012845402669027553331227009226661295926176102627657882106615695179180666559724394193898854261914045210694372927504060557650846694173678586175996510893530716846220713013704122711559614631229677859042654609726558815069555243782726810264925780715520967922613381163069614047447444256573485088189255658241893402655400377984780007216943273081161928903022652494781202701105869572975422958949743679489094316743451077558778109740809686326772239602500485148434991030344287320283756137005554672120611628949269110713272836554249221657983315153232222457713789102636719258892912427461086793468192665135647863192013797938958258209537196291215013339055355042871213840149985974958818900494835098895733754382849759588085460832175274252321390535009593626398435834665854860097984255966178284190936607600690938315722947967584640507540735836358480695205331210426292060095863271623346379987943736152103308873801071779892990452944317125173917293859144862540218364564098119218804717684753155749471509569211462542721413973368946775256072153041958703321369454516658471175630546728844364328186428281301916048749199587418867200811196869502277276403827799758350044991984564536538093337733332780451191441657927701252812652842464463115462562480993125412649018311790318095455943827810657998060398241933001656732185351540279381623000129645564073624448060562489527736284027974689649105254572573425889221709402860581225116360559236662352282472436075507510252053082629163665062139075167440040601540232956992848084298560333441231151042360065778701077665870406812339273618684903948)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [356648170878889568489379886,305895129976429694563031108,34831632655246777522271,3050424501049698372594478258273,111949289570,2466271563903663596975080740963,1246944813012393125806699218289617168832618,285340734711801392624998507,696981374102783355927101626065837685217389,23204334447303388507430738125690993,84415795448678549124482310457865508979,3723878399124258614864468777078,9317956058027188911068416241286539404453251273538647955582,32470161148251430590592,30992789678531565876407676504610945,2047375332365407684828060050179816663685252,454574999821002989960435848,36602447773617727248522,304682956502802060767795340,3783299521304906568672933288077,10304662526724178028491843487176847,3793203040733890052314860624016,85080896402689045516077917554661628053,696971400267890731298734947268478200387735,696981374102783361978372380764608531011737,116241963162,3723878398533872701733869459611,29938104371886057809117016161917090,696978714916565619247766071640161929795747,3763492480381354750475570649252,277154422952952319776017004200585205929,114096773290,696981374021574484519590694426090201553074,2436495720376259463439580764339,23909826915584906827957,297423793991242611088890038,28337117550869238257848,295011108088938300936132795,2545476756236518946122540259517,33649779844097590302911,36601258895891119216833,20284846164662158320711406885869764,23909718829193849739462,2476109802223759500190170060999,34684040540910610684106,3464771153100419064197513128254731923453667175652255092105785139042509,23909772878986988361934,32321614270791040506064,37191554706249824999634,32026394321216353147092,37486702611429177891030,470287197922664710911760600,459410703171527897864083674,2505892906980809658449489991901,295012731564574974148909279,2228558062140731399351327824096,30506011840789780536690616122513633,3773396000105323967916474636514,51629113407239584496757324089475647098902526744985019845220582,51629113452142761515822965919944978950468771352353562957224167,51628770128233314657425304850480114353914833802494246407936232,51629113452142761337389759809678700472959429372576230456727785,51628770170146625147985134734815717660258455796982941566146794,6302367049981257683728255968274480068721866165586381543660,6302310171990796241919569102660889046975450441878508706029,51628990831543750616344597967368676882140400493220833529207023,3464762923367749341371638586151142413334569193119786917170581314246896,2228553225847157128276899797233,85080409446555291025279223808734009586,33945143970446965807347,34535439789602838223092,29517817271173190392053,31583672463447323908342,29517817253581004347639,308303831273912288226482426,302259202175839138057459963,360275538129065881879255292,336094070185619924984600829,319167042135229309839874302,324003336069812544786798847,355439244482743809409620224,423138205676134613663029505,308303831273901293110204674,308303831273901288814713091,253902021312832249476520196,305885389230775280165755141,282918750245189330402220294,406213243949297436000262407,257528946796054668970465544,253902021276796855387789577,297423793973223807016081675,8600633083084024328786146398640396,30911660032861337989466484223645965,35049271596843900279592537636477198,493256788495342665231177999,493257378863210619048630544,4278463442890525758129441544465,4090253029095270880087980480787,4090296556919147956344774662421,4090301392622498481251604568343,115167762712,115168221465,4248709354123799555275068381467,4129915476241102157048018442525,113023031582,116242487583,105504217376,105505528097,475112864947218479671548195,475123491568991181428037925,106577565990,106578549031,107653667112,484794898125908214825687338,489619974782594029768022316,109800495405,6302322144612387684415934755172232606168481828171813263662,6302322144612387684415934755172232606168337712983737407791,6302322144612387684415934755172232606168085511404604660016,6302322144612387684415934755172232607053961572506890705201,6302322144612387684415934755172232606167725071701004097842,6302322144612387684415934755172232606168229626592680515891,6302322144612387684415934755172232606168265655389699479860,6302322144612387684415934755172236234569290179342796888373,6302322144612387684415934755172232606168121540201623623990,6302322144612387684415934755172232606167725148667624331575,51628623008664679910735337514370929510941424103903302731635000,51629113434178713426804746950557717623791125435204970059438395,51628623008664679910735337514371048365274453696573577786333501,51629064394321405718361279483452848813897249599524263165204798,6302322144612387684415934755172232606167725115682275498303,6302322144612387684415934755172237443495109793971971594560,51628623008664679910735337514370929509731760414525725174667585,30255578934535570725186,34682797512225863113027,4863988756925356358,769323143817802384360870187003186247926365469996783945,32470161148247404026187,37339633152164432025933,454574852247070182097590607,2505892906980683546669371758928,19797969280834683930549271726266706,51628402230521340990949364301575912036048751674040571286296918,6302310171990796241919569102660889048451604298940990921053,295012731618624756815862110,2505892906980809614469024880991,51628402290386275111524773708928197661173071637662767716276577,388084079742198385351596386,2416735833167861145145346496867,3733781919733761615448401385828,6302322144611763198212838054247504987933314581692960512357,26043881732822558899625518589286758,308312981777792936201656679,28383135662042361944573744345605549210636481004413880561608656895978510696,3464754698255639559868183672347965897339228548461227413010014052587884,286545674791597047582169454,167502525477800362327216208234809530737,3464738239995846947356244995642169107899441175973319840935477733792115,2347406355559875410397355841908,302267467019816075650636150,2416739461273719753907621894521,28383216541885979693737522562244352250317515416603144876897815018989721978,2476164203885642158507327035771,6302295194155437132682919343973930908840078575024213367167,308312391481982578569746816,1904778990938429137225693156037521633033729259040530234678379132657921588349671810,2476167837747515523384649095555,2337456890013122228009368131973,2436525944407211570107343935878,264782796933714012697237896,2456291877425353621063954340233,2179001772729533281170834889098,170825595427642525089939519466132609419,6302367043769875817628722368404081591715556553489621752205,411048357058066173695498639,696981374102783355927101626065837685741968,232513763919935096510417189971234141893343691458973184755340036304271345752466,16950613574683404086865992612748328347095570835,3763492480381300689674970962324,277154422952952319775224271699651991959,422941679686987039754767074341783022997751077708219435366013507995,10170294133399294109311005329875657360950991289,85080734133502651064185549435918653906,1164476290950059088155814956174732639917590761257114078,75729799970727545523862041316817633639645209935001110085573103,85080409565402373451361176314947869177,4129908214716200112151453112826,469073843767443327503440379,102285613564,2238416850724273468736130882045,3464723429449759097166184931355597631575065830219745784954994119973374,422945697252792021489135250220903548966729303490188194574643796479]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 297191032595402940138206588134627996835105345401587957690449225825145431033239373130659204112641126309099467310080987720807403253737700848000083834667664937504631384453013332850196460130339154871170448078637506775944731111822850081007325917239191642629925629944025616218728497853291030222200783444796844815295472236435484002812639942970406061201181827640303036706534021616842097952314087142908189912951044574207892058616956933278682263263511047091788279175682735441438981828055974672933974748739194382573482142231625688388607940622853281525155984332464773519886691950341238027819575811953894919261906567480241938413827516344298335290062258790939317160672234772505919482128627787607835059029869030324291347766691145205748919551465067166579256289958777393195389366304586238340414887844642565274634731880193922483877852469434697495167910485878279869885353154163615298492789726793889357524126648146192588639510383501849027597656715955461530668558965708121658266073440740902213668111605241743300441153992477283311803913986171018182969819646364708641762558548624346839733936356319003744315620603033201014708972158299251806489144675962646066515941479563761635838563966799758042363084834936665559811952546829535505076915910927038711917953166003246487049626723357067203105617664719610427460047668657475525938823839330207435491587219212692457399337856365008766627648019663173408468646333475202279689961208972251517924338789650838879519112658404366850566198987010010175680482565168384557450836648961832712458157228676637413444272530021066524382388642004953672492297460167979441942893780324182098366295098145326705784988786229910212656520875215507951033677370430309548939947701940624262572266914164866154284314535430590533540961081887175775256545871892152924017281706182877831820380042454936974000755937717255808939900349715628804013847379939651822618118866133846060204259284849845852338002397890170458140595584405216499292296598350252403695609140914505558500557456715966040320646888614237655771772597000294658255963472335139534541894640643470634310406467563343877894058189584097088332967523501559370531154612816951114679001064287199370492430981142429920761073102553159743293553916421776314440766341323774543071185949219470406005688514820451334653188859452723628614130950341761630291583202963841357779150555006759323037053402372931418328871173270026823719610961819211375761685150764618084961564972256103655871661645978445682091198336298826157169991621046506299564466362269607043030663788964044491173905411739875082662839256827190745126240180357022391644909614247394855745464670539647456011421760627228161726112654639909780685676987812097652636212462116577181367532026814368942591609430865722698271230636707739168299990112025033683878405484175653859379151776912061978103349139424165157358915034997232488685137530874572005262982388108463869113753359854414260042988710185800390730143769969973463188820354452523077762216579167151181296782615333538180988086447947103820738290482269119747461705786924485522900978329507638901774191136914784464023075228329204222513125707420832553273703850291473973695441232980077441996100450209751572171924576343303815292041979973342562387660040806639328675206241438505383449859684617197007701598406142559693772693179772652782199048300883374466793452459284457160833247171859589825425085853136188111592843867808700190207588682162861608039967636276515948597382311550860910712602883612936960687714640000195351749808895908453348187435158256713598708437935264226154977615814419349231809578256635141326254990889397597176640707982309628440152473782519750528954007052225)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [51629113434178713560658218802578071611744161014565313717770752,277153449228916991009379161167478528514,31583672470044662274566,2416730997464582686614689028615,2228558062140731386156382820872,4159633292952730481638818847244,244588337076039802588686110220977740301,2436545287220307378776486648334,2387020430027524740010880670223,279289906678997778231400977,28337567983399742741011,6302295194155437132688237148442514252824512966171980765721,6302295194155437132688237148442514252824512966171980765724,297423793973217209137469981,2079965362136568718453262359070,277153449228916991009307096971806906914,36306615475246240864804,275660470546840765208893989,6302322144612521488887125938911081820478117718340849146406,6302331127367138432467578995789379250716701686949242772007,84415795537818699746357208496049625643,3060328028448395935792596392493,304674690433802034132425262,26043881727984345999176293940337204,19148892559436573398894741836929589,317309547632615659758158690172641915485339541842369082,3050424501049698372588841572924,2268127411667122595333709863485,470287197976725500236962367,357857391305911442713320001,4040787420632753455921579235915,51628623008665410126308892952474112927863513378570842076912205,422939871759003796040749435731576831637101783873951950318796577358,83086567542033778560863185592665512530,10304662541231287863867394925828694,3733781917667456045622029195863,5068680622315439938235106248939357037134379435150433123075338419706461,10304662541231287863851998541519457,696982703330828670540887690939094567000675,287759176754973586400647780,287759176754980183470414437,2069121502376488532258625379062502541662824,295011108088942715088804460,85080896432399607344587011642351164014,45677323562231731524274072920384882694458347559535,2139420334093258523610740038256,3464767861488580067529718378097410622296591803130505281521022577973873,37045314008291889781363,156867727846910454503139608633998449268,295012731672674566862412406,2228558065830944903022669634170,32911838036754411625084,4090286880789503892529684617855,2179005401573027461312218012289,2337507670653596706381431478915,85080409585200949090504828480282991246,1350403942564537833399225782042702287706783,307094757591989314265684650,302259054529806964110564017,1361255759516408360197053730528824851634873,24096770406033785638477357816879807,28383162633512784452456934449839037436072043956383792981251875619298646721,696978714185903634628921937929201616296642,769331183548727672144841804707929262604937966193515204,25962752096817538851017280992877257,277154422952952319775224271699652516555,19148892559435539444334936036514508,297428959638095568348846803,696982703574217583366856150860193460918996,691536856150918650112532729344155108449003,29518339723916216670956,302259054529800367040797422,20447154954256206821151155791469297,2476109802076023400422259464946,6302331125540261369470396735829726963578610043164915178233,696978715322273238481558189741706977778427,13955308070362652726132898336479996,10225193418219527299371861103900852836386578946086748232465,308303683537812519241292562,28042438110221288938260,227305653569578170133060373,2476166622032429292946103638808,51628623008665044750899560226744562006655334307815928093776666,210378477368560881979759387,207956493658659112690785052,168822178809387606603971444087015480094,25962752079892577412441265270201120,1862070986719092325309359889186,31879811277092125317924,2337478651563319006872571124518,2476152119645536931389383809831,295009779833293012843764520,422941679686903229943329710438823542798325786347490212823604435755,85080734133492979066594167933251492660,422942282509459945217714261300867486743658513370444044879197936437,264782796933714014039350071,3464731657976881971877336888529196973022978863725449153601667555695418,259947093583189105867266876,2436561009897618968197820128062,276876482852898333780482879,304684728561369168032930624,30992789678531565876414268742540097,6302310171990796198360102742124183669261673696004452686659,691536856231969060364920366684918390987589,307098446706524521676905287,305895130084535885419649866,268414002169590742817282893,51628402230521340990982031408800322128541235636367215174130510,2228556853214911784722152954703,461828407020607583086943056,273244834714925284021345105,3050424501049698372587767831380,18243686561005654557808087485114705637470837593,388084079850297963568536410,24989077562165678022353925388409691,37634727000958949563229,84415795567535305761764876140239887200,811318242742929391389610644408933102918497,1238086335987229873867779775333,25962742176372263129399068762053479,85080571794990405781694210867874372460,6302310171990930002831293925863032886375593075706969758573,6302376030908819103904759812857838771936816682939928845167,23909772878988867476336,493260478438632557954407282,27599482034482358164339,5709671416650001301324402345147877736311987060,32617663014660034665333,257528946742000473762339703,274454203490631046900325241,769332645050386781119242948454423634988934044857965435,422939871366684936848331069326388290195861345469061335398692985724,422939871072433820015113551244653338196259509746286348541860551549,422939871072433820015113551244653175907272119590073830366271282046,27599554059083795340160,3723877189608053051911195859842,3525804365175551058874964515717,2227012519653604516969650643044061765901190,51628770170146625281789605925999456509472765432873110602029959,36602447773617727249289,2357317124706043034587751717770,28336937211149866539916,275661652219459536560626573,28337333651061303712655,374183153098463745821511475211967241250153042697919379,696981374102832885625458337764288428252084,2228539924121150308230227041205,3050435381382074904257051630522,36749337333015270103995,305895129976429699126926269,769323143817802384360626798086733206769643106377964515,51628402230521340990916693206261846589695282516068682876361701,217632326569434120623266790,44214974365898902536844484252674918008472383724520,2387032521352242679496432884714,422945697620632860222443558690986573769070975030043534570481294316,4120019202840080170391631829997,15603882792095793993455932267477402776894442992318349407024565888093612740559571819507,28383337896203787335879073458611791554499596326724713197125867779545930741,3050387024349290319090063023094,411063852395152285389954039,3050387024349290319090063154169,37635789863667294772221,3464738239995748837710076046202006196242134097175562074358829565647871]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 100685558399540279314176997066753917747028826985205538365212312553274858125171239820277854197782908427620483873946620448612777226225969377340376295306655347477433102067487809785952083079730182759748275880334420881232695910826562163122728382249426602786370047612117555257100340489397095947274186314708194659775409538422034465891721028333183158877974802095122631641560675019885674218461461272004873860964989176649727534029052679229991056111328932904007928500985760317243488657626928819646644238205522940878875041504195585094451382910182330962296016826847574119892433597684899499453769177508250958228593062732696982985965339986490504427291075129543747495072349475379468329664118394578586776761218180634957984268458128624555525930311936068929162383520430900222540733459407063464664232609930594797214567405030542512951366532361477426405885516949746472652029653222153245641110923717799794828956787648764288879633282764171448307451000068791373756606212169439797046420988328911066425000444239993401520438728415107952028843073683396353796868685272195083030678877959790240834449161155421628129401583655123456409297493853941479971668224696764894175335668490571359239952045053051084228878221705858525506916017939706990152922412875470713595069947297235912153858036743690685781810900700558117262950991057647217476279565243598379121648051878506831209826619838520559888111097224749742178532418687846638101857391969184167897210375945822718966837332675482664657492262765787596312811625126230203534827796753452150176758262004544780121556462040660076913835687052645318360708696717577257944218670747052729143179875533187860206666027281214669320006211519698414093842983453498113507748209236511599290658925327799752756120607068813667142187829137493694346832140460385440354128031023688544964290990130837146712765471333564614274604579372832265412287950414421002332208404805373477083676822792620106904499110723356900246085742203026705341095966472977688733331376074347675836963360757196228342935405717963824516215134143278648456215834668138371360680731474781253073741628951712036813514218787712455463377530994915001751098523611214200001733575324436799907727353272769344086254720589618230819412387314520052851830782534622658777662317998598642663992965939936327654684461763516726652447692648011908884130821829003243575414860563327050028668887065325804836965506654337543312542618398624972274990604760618401293574999228452027033571344737462272432346898700232962840659689459595166348730498413735875147142482812712520518767260804092276352644446148686637582827508446399932833344530095690287286370440472092905462999807125900093740887415160038689872818453842113857875085162630742692524771782105355969151959749861493194511947093814230227305633464296459912282454469972623689817478514858096743872637594255308163398552213515118436750812436802984149659287550266475979539693240181245683685031411242668520169794826614227167534941166456754005215759250405112981774113935081437355646941361926091901723515486837613278464385849121279695074908413830425963546663209928390069333055609044775938458029022969736092513048668475316988941878612767202204300930913562496257385896001980630645815052430282022722957858667580971975621544524559104363400368419142344991216012665456840480626152482633385817478725686045527704175072224015953681941422908088506658496099525682777395552571901574323272954080462958304441557636244615939286475384523191597040977611799893063043328190845364791735277111111153566047131689010904621801223520687975693125980140754793984064320594058420159108)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [297423794045288006176939008,577186692228215919112461915967875082034177,302264220284781517201021954,51629088923230987446268067678985940718038925570689854694792196,2228552017807249618943145876486,2466271569364566459110237281288,25680714304861597834250,28383162636802789010121372500991967837524586164482453627262069629739375627,84415795567531677508404396564602952717,285334093019179959473773582,305893063778893483495562256,2228552016921805903403476589586,193449531919818644378655763,232516966478544401793060775976263423456204208005185187381862958182109422066711,30830500685096632955841576960924696,3464731657976881971876970844048505636371576616113817028305389750623258,4327282088968797343881763334046319852308926642090981453107323251858466,295005647204103770776640547,422939871709963937636736276625941109846770367915426727768953756709,36749301299813494135847,284125314881608709078588456,24014927624686742370886763183381546,3464723429449759091179508671005699051808894256291091156353160509168684,33797732162838648167473,85080896432399606901774991719746804789,357850307612056555664677943,272040779520321841877621817,3723878398533872664338930375739,22717170344465970757331703403486269,51628402230521340990971145696777987624177977623049030671309889,2327604145616478826740408556611,264782501767774641478081605,2268154009510857614275298368583,232140323415804269529701448,304677643984709769514196043,422945697326363781533612453171514369017403713864982893622010879077,24015373314535170207209913720806546,34387757689040325975219,24501794604991983818438259325312181,3723878398533602450560311926127,149555675508627120747522684244203806066,25962752079892577376412470936083827,307104349142302925967629684,6302382007719140482429147105902232127613715593039116017014,2525695103493445145635467238775,217629079942488143663766904,33832128924828120125821589575048569,28383337892913380823006263709467406089072764805311201104310426216657362298,228514579479236175826656635,226094366260204621716725117,3644650234838800546445638770047,2545513031981398008878019091843,1197934844334176260177177220407364644117892,51628770170146624924798010336380603870747028403327791128681862,769326433668520681585643078059575029739874698214546824,36601078573765005843850,308312391481989175639514507,4090301392622498481252409875852,297423793973217213431913869,276871759855834540557344142,3723878398533818590357076352400,3723878398533872664346716020114,2179001770811017847711100738963,45677323562220431382320058271890768614548440292773,1904772657454161704703761603521476958386910812951856094803716631852694208070852038,4728248040542916470460336760747721006661180871,3050424500459348492647939055049,33797822254624552361419,1851292943533957138917554248952940975529425,8578349730602711474176192615311462130194021442824714013645239414432525965371684690712852414897663]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 84534026656381381253457517877626936920317152556871075652528704155704304820740171221819517145316021097800116986269741615996139143435040665889161328831735477022787619702496994258959976164212743794354158296277521843279296988742838409614116270783833147836843534196089592694725869743758335078345334937601462104442923311956754258971465194660587299390321985320351792961870878833530519337744391261268388694418022407921078245735152829199016613942260270374307395755796479762907029097309544819187991499447746834610550887698568118301499036938004412529998917236041106734367163606984621146579401468649481043581456231785307200335964942398213910969119424915926732306177384830579241639787467635786505609859278295310797124473156181599493046532443007764859713425938694990234938419000081238769337641519947938425290280820052075701068792906387890645338445879456024785529044081930330521849466544036264403437704217240089359403370852809291387611466462578175711580838922016098237238446961503248753652852715762505524949763954056238627456048883197264606588899741127367873924748554976616656183959921408643347794821382081262108546140531683952524542299396294578238248677457052218329034274888549994007380402986303547366812343394438324792538190197834223961461599021275390532557635541357596666421287656063730032782719746822231530171254333861913203236333906008833924985887371877062919185825094288734480860124145768340596629726681687836479465086343742239591513906044569219596578003984828423130671127737737445718691002560331498696517466584170379561069925747084583523493616558474881097828044825704689618620692880816258372541953270105055860564714560960207445219652868723494021401348415404236936642005347176110163125681634810535740598856748311655645649891255445170313787386709868993813367734338454354514930184572533655309648314785397805018921893219520289473288603190704565588504537303623473420693696502389690344885585997078221212286239579814797815947336101163658083145253006281529348136328013452428378936271146690978312822671814225967003213920394829123901759904710491255274067483039955981339177721361218413573997713189831926223033197661686429107536860639295441514148067483572638577751188795198332521665868298204018394667027203865531553651537360432878618424584920780509208837191669904238948380906062017538453921608045894863818718472002345628866842292715508975859071508731335750524345595426272690844662314242421826318386090204556882224135327747513276455991810239062538620582844701776550185832659496784974150389880314552943222837957433768524809805030114857805175211073024748513172851717296128750263446840965259429122911212204484933116689987220261798891564713964727332844332640263276946617892049064734618954832046274203713278057042043250176487320617512234988220972655600824377647346488865625175298885537540857600799611683817542654944451977388071020563770110361145018651361591712986693950924734810840018796027489719675739035480005831627342382540013843517336787496680732207601143923449258322258107120184332096206350214480549724244279108432308610024765725766185241746906078801011678165224645688780525002)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [625363248862177752031207093051114491096197287082891502167722696222,422945295861604856687058188390619285629516983121912894100425973629,37634727000954654072706,20284826335851861729320266833141636,1372168058208187650625782667449960718180236,51628402314331517937554295761246150119118135026082235091820432,213351479155282402505389974711704526741,30506001937269170547213320898518934,299840317068524611945897879,22717170333583424771511195684872089,247857539806734889492553627,308303831273912283930992540,37487243005998113791902,27585225980556892053241351174397855,51025800463924218477693782187730500614971327295507450649419717,3882326258719940343936451813319,19148456740462739556785849406529484,2525680596383591735890014740439,6302340108660075082304395441041292263044503126724998111192,33945143977044304175065,37488324131611509563361,232137076789023220387848164,23319422840687685050342,307103759657210868664344553,3549205980934086634,769323143817802384361275835194046665625848948234428395,769323143817802384361275835194046665625848948234428396,769332645050386781119242948454423634682689270196772845,4594082886394814446,3927605124642086895,275660471844029208750071792,37340443892473248227313,35126834603619243171826,6302379018949095147249519980344963465966991966060496068595,37340461887071689809908,33208084958790971990007,27894846077230726389752,51628402230521340990916693206261757451967824870615744265887737,27156868263103848161274,37634745028553745965051,301056326888280691521789951]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 704260606319645006028751930264117261710315446010816258033213244106568949835155574206525395086829901784146813990158586638223470929418198429807283078355431249525037450699650878843247761203079430185262271344498438878759532774343841980647375822062169907921162461974227904183652030175087386762558597374016264390937554796450301449241839990488068591182527023377355422907679751604291900978185305738333164631864289506501613646837038288782413556393058456698294846041958749739492475224488950933235947368282719198642792805752652254844461299967096826680733068411409115981237074112045484468934639163513266406700018135252101302443090459053349437178019204725217290979270136157118165965071212340562373490185596547210947786722059157925161558106024619527988463694973555838128439933746354882979654112514945107303745251108919638296850037539978209134995042382048500091658977957324702532174728096507884629454671624679844097633095006691537943646721455225100025343486005188359453840325722299650611116142845833619639644201752724726293468200709703325803121202688208895791935263008237045826595939666003067442139719678757485759101256443232067153105767706169251327271305359739702490764952175484567874430883616516576388140903908338858085591335655026639941835008320350857586976746969972762898975642876540302681637729869239849308762833303435576943665977736271508502338296266901698430407173411325171479977688535126531439889124604128316444294196178928290535341405427572277823633655577744946428392404026287791289224277903331095391587626903317805576414255716011695664934156368248197213338125759342483702239871141464250109695637691042703034763465982346429932370218364392799517642601946422594039990890973089309427019445196110748293291276466163111586606056591676227510896879822243320623332342836250130027529377047053957485920167832386420478635029180488079600191968973118360587170284357546765150925585222750206256138715908603730873541469423493319872687774908126973599709837476282846256014462686795968497164493053798622288291048184433795726850281245320851144982891945064075307394307454860784884885779605983470556050519691476644088752023253597168278869100052167019860641029123578651830276934263283630468784783778369888517119957229553717451237729946858754533108251811969654298381045450391862140520886587372467930252098793790905134980179313020625271514987929907390639899882184185491803679646908548422972731318709415106297601977066933596346606435511093197411411231102255144582912808777411804154612194151320033351289757544319866391892919989217216398553628093555747084220527701606226573716575176169461729127442575121074024211410476470109714083156555884910973930986052992719345936378699085790196639674463682439060998600497341774052968783027251134281629678956785346346427878501169183091748266607948254206247808227671989581102842094361344770260604087017189689913520817029452568960851964098872170060880395928754601775619015976675518435723246411185015613527416235429609870687458035389)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [276876482798848542256013312,272039746358481350119563265,276871021877967608932835330,272041074776381591135363075,301055737187024657055358981,454574999820965605759787020,2486073775323033812326495166477,1257893376615922043660958736402,6302295204020796213903881990704714409134828540671825322003,51628402230521340990971145696615698631951675410214569353977876,3783298311641415384663353434133,3464762924773918239756482619471419903251785237941079939950339578699798,2990941722028486155076035452951,6302295204386171623236608369292741725241479204073146458136,29856964834787577992600495460950041,10304702129925102784113584255574042,10304672454429650234265696719577115,20852654580225308662357477175205916,10385831803404904617226887637540893,29856964834787577992600490628915230,10304702164991478743359784409112607,33832327020622881016240913838645280,10142403264408420234480365308223521,10385792185693475230774514389131298,33832128924828120053757393903427619,20608176124192823071773857920720932,422939871759003795309998617062801896867890815751650885704403427365,10304702164991035931339861804752934,249923746626636680276808676727407648807,84416120135610186781315010644698669096,85080896402689045958097187395152945193,84416120135610193864954839932163858474,80427868191265308566993721445680717867,84416120006802767036113277992681087020,3464762926782688883774300959303197211242626504727137841399830771179565,1241490983080968519200789682732888321466414,1904770847981857568647575767759314970490328457401998328665063633704020972150235183,528232676876073894516816813238076153816590332690841940058263658545,658865096222756300276205136945853451870259,37045548195469024043061,20203577843105996864890802501656632,2476109802076023411418449387577,3723878398533908723924691361850,2268132247813176961412035649595,305886274782577213576650813,1677068371670753600593998911891938563760196,2228535090779325331316591239238,2387032521352242677289356566599,2505862675570295097027421446219,696978714916070380360382073191302124806221,305886274782577214113620046,308312981777799533271425164,2357267558304572857429726273754,37488323869906533654749,422941679686903230674080529100951201714235112625613236124494635234,307103759981406268281626851,461847149182795861154799845,51628500415010279420057839716650906544349642557821310544945382,307104350925728376260305128,10304702164991035156725125017772266,6302295194155437132684913185937897721558668781122287837419,430393531643407235837731053,51628402230521340990916693206424125684445456822076321844994286,28337333719248204767475,2505892903733876423708277285108,28336937351888429031670,422941679686981053444060566963429654977252409045117406471194452216,1851340786573205404646491160354512563904762,2198807604727427660518250979580,51628402293379430464778471526202722142745220178317017282289918,36601583168240442188033,6302379017852790491494402694133981326279498123717794636035,28383418759587939672004489254914968683618677635959454789045222733702799620,299849025319003227543576837,308308849382854663074554118,232140323776226381211771144,2436525943521749829174854394121,276871169560024181851693322,3464762924773967288593256387675954899800093660043798612368298998014219,295005647258153567937765644,422939871611908170091334779760624156275473605418006427133440991503,302259054493771569484636432,631635859755516942799583328910709858902289,383169560621908991149091840032848311675872798493057299,37634727007558166061332,25962752096817538851017276697387285,51629088923229525632278743208605295594916811189212923292852503,51628623008659564119765016517939340974638795593629693677707545,51628402230521340990933030747963707000684908447172670692565275,3179184781248035129604697268508,32322569069099636367645,36601582976923270947103,422945496434576335825789570743588888215890151643958250567565091108,6302379018948916561598238236864243124158267466149658927422,3179155757435102593695609921863,28383391819387126317344919880736737778197465963922924822349837887031091547,46773717442733086911751481922792715024105621561695,10421448635730333354304192562361729984118289332432815661411,1125538958619755743280582323031739373382975297352769893,17039446328262478808135854632372276755880878463,345581152806291136015287834894244531176002283762987128265503765181047530267025,1146436966829645512876877772344958138951609180511936919,6302379014562939773197177840113285312194097714611675767294,3464769509604485258457901153892808965306319351618594651135826462024191]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 552781808168533892877113316203132569609047676133177529941625099335547069156768948787875271786597110070962606228069918689862312577885764363675321496759944751846985623710432076307535619375257263486668128767774970637547729337996330484981063836715472555471539297614513320505028055589646330644881148829967539676571859149272883807260171710628771659303243185259497098894229104848672874900019178996960810644882182808366734401101589573741463944001068380811803575328079188304832111044333013862264021016069603280379653838267493979787323521261407570466689432534722396113261765398101969592594548576929474641685137199157443203083351731490146115548070587510897950692085481029160514838692897899905478715517140268463837980648077474233371571884485980064389499388612282284998889060465753748646836132166235552778214870189015716472544028216379743880068921073362871937974389794608971762818463302967980976671136557669533526972710667108175016122762337318939745937540780095579768620001200784282218941294493073689431507899290683479482202153789504059025213318759791076610347335168325268902087361140745117976515548319687460907031139034713370019958751989442681488515424663130333793362143141366260290569628139552318392311653603675959843513539317029738577121367623313178862461694849532904857524431677534573465370216077438969028027438848565757259975778591241415016537116632612289733561748674971115981632277947035491126454354551879229971839330382662893593794621751188336182641032802332299107957412687116034940796454985393590729325888685392850596701736746501411245326955950206398752783101791590076064043143978326261759766150869832433533069119211254044830878381021049706420089204137648809021991927095080655856384449917190391920700592594738095566542475062231205185189588974064610843394458707920527591255354820350449550315201516265088472635069967685345845374594602354479970474567441000280036771382676919151132566404248153771309660219912418327748889575716535800087844332685280940138479564389060141837249201406482617824609327401232639063181016137484870463859143759467222969596409900018143980570879946358375582476603302726470995828068125826373899839066184844405780104121147496006805277165408865082524462307057011607655713379995626851269307883769749751380591690089049439073380969198584262386931508004010855484881757494232376450179206116151371001966189446223122107604692509844550769677317292006319455908554287108418882538740906266592994611580042956091976432269318664772639076566619675286798123241935589255304542721535065780542171172468842469492622768266713646238744999672115343641777848785534202124296911446347899154272776977318163328200170847474201408295463756413771998345360967096310521776673499597181210374481663084227067170494958746573410662099279094159809456893124926297475463894376599479309112171686722017122664626682328437480297917284149319672176618014311661339873866254501530913931541194904622799084715290119364641839090968916721684522763394302369167831768891362377188100570937537616928791946248077874487575342856245509340428108571686578499264680976843640324200557442894476562259020323373447379344220701706446560554424655259482106594421686069577569870320884920038865945478582743974745314915566157473150941204900963030879723096085512921095732159589237096734067656590516214287346755200398)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [41292283394237980235780516737355568248007673717272,422939871072430825397857192358509952637905439544122230452100833829,6302295194155437132682254729976038452231792244801160913666,418003357400467197770650153446323193224696290705880684812705964804,418007978156576929618413663428614690363535348180917885645916250889,418007978230175633907299891484975724522258848878588759243568456464,273225012584854862394799791531897154327236636528618621100717025420537999893271,2047303560868891409645643513775436011086618,253902021745186611139289895,769333375801140109032858623060703773226964588090926041,6302379018583541152265512507313324335454185447777484710910,275663423106890615898809343]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 6842220185623201011444089654156919272429683903066983343009427648728692560391986194033820268309606628340100436870036653366166159674808433912417434239389924978463409742049100847094213684092781504192411816042654471231461508866814233417764603329786126163856392872077804167835724135871349889420857057236296852469376437938229308023686511314065126671273176309895607275821319470109288943980046573960376252600647022249156101180265204522807066333657836667140910752155449886628439215300637102827750775580816822797243447297975252736472473112505196588571547424946561384497161839562412794980272230203182490995904614994717246187337755116967369768280163982009039640638719977407143524420838178411297884641116653363443908829575875862994483437928325392811209366357010120708692651808588198516530212231390785223229794758050367553710222873413893812809341574668881086787708079437105373071854317594955904547651252628067300929108323749770216152834615491685336454362070132281992881044394378533789676399906871465941799415769207149964906044680779840149181375595382434003643559463521164848927336295537514675500126429282754063913029918047029824198487631333813873296998933364732067325162423542804629171970677821753900496032966080309447531457934891709549388129282805871713109080659110499515836096125918402476699077972999834201210531191454108099716996193004467023374991336847333966401232035921982532971658887881142708048877737458677650208029829725636560556844497328725533318700901955098964432624403051541652285085137955482130870969201867430550591010156977078737631035497481540412950145883135852151724072665438721532391392260701729860453022106899962896957720776491053661067620881909901338161404470645236202491560899593522105363894170694863097552318662031077906717634219789782614457202419181333990369959347484521179015234167001583437076992256999634387053391653195788019013311189410672031878236972315417597322287667235178467908642447679535451941740351816733403337906234049902734331915797785965768565057141940847329609792855881174251075680126358390278108015842211353152037380645543879937867906785832479288249071458736518608386452269527188417397928268956441762619397126781956223772399086010109459073711592739352474541262456005940366766435703573279125223141739302149181228869366938188564646489793476321355942380225508401774066728280083066333570892702956883276430816648581569574111581351982944628883895732268911058966625525104209523200296462214795906512430677943010056894984844283999840066345640430661139586413494928942436560605489533534882296393085793050147826486195974956669402679668264897027249841979740169156086534620978484641081169606688851462616594432275293313458773535902391734826911473712654090213767274828610786553325822634363007968087658697596918178891146174880854061934410832871703152656381965553207734542698808468706840763508912109475858417)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [307100807313368986607199232,37487243104964090766484,163512407106055497606972960848680133879,24502408684908899884795727566808315,33832128924828120053757395245606185,93912765600725110965925124885339816025944736703813,26566049797667009373510,28383027822257702210744285885160417711589806086300437592204548077413246279,6302295194155437132687571641909630284807188799705102722376,696967412583903371714232239643079863739724,2179001770368223919152820528463,2832519253416520878227651765585,5709682301697571530745411503067556399972754771,696982702843971547809843369277776825296214,6302295194155437132683583957952018745623061217088833365341,227305653569578170133161310,769333375935124252637171224469777996129999370411353439,225993748123297664182642430146966758752,4209150892753042062380757427553,3050356800613450073411470665059,3050424501049698372592063325541,305885241656822690489345382,6302385000873646286022707940478860412842282919223279003015,276871759909884336914474376,1852167466109120750239638463888,301050276284162521898821024,301050276356224514788042170,6302295194155437132680260401154999687632372052692174218711,2238421687165529787589800863193,2030448969196167534465169663451,2030447760270347919835995940319,769323143817802384360789057363556220531679108280985056,422945898267209031421332448371046985183330186583592290374653355491,6302295194155437132683583957922252560514282890083327911398,85080896313489655757343784095185217002,1399406599920444456524674592016623003346416,422944692695736215184542481874930037849643638600764625297569326591]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2051809628162326326347074723914858408001793577644195358388390478301235584976739699527784166873757467185854088419863408847115405336433241090150574324378538175275410171127089159213372775714970670047487308782376795561760315799288640209234880102458783362170202506764278179180846048367596247419114969608083440359610786231473524659484454987696884512576098404077017961151678494081914493265774414747927979197120722353001117811148588037396729206549454316443968078278480887079731747184460846210733561011336190371775437944034557527899264559477739836515701130572050766599713413019030827771391251036169651640036471552896124156153928074338128342356711728645130031594032770150451821193824435031511377131600140158861549359780600661057218374316157279398638309604606266163454323076777146382665005451869762727313369385289134472991815333562160038533083822018056433501649997996783786250769217623817933830946706169491547240926590265443997200696717319557381038819731094826834902620916549865970555542375941780644817672870183332170899820492935200356184511199091369420317705262552035453031811373104535513913766178440110965720997054667236848279607893366609368547293205664631061671981989525159445334415395337644507319748476362258405185353117294359294689439731788016667750038646574080490129805594108350789360111531401283265163053677433646388263420622742012891242922403464041286187157718875780428833048263883703483375089109169866932034534518346849782337355667950147023324874261018952502229820824179397166598343977687550657472483508336731912963293261221166848070178985944382998290887631266771926261404804824682623846657925810951421984414643919366490038963663342471202013233548157906367359136900141479148704915564303508064192841177480166941929411935943201115103213505541364887041423504872576240704310927197000875314920456109520759445338982923678386847830397786241238062543466516216572644147949103618227535399801697774365917793129572203665922478307425051419367942653088827797497752240576365739385705057750116654257772177126010950579550330798021696375571195336443359190253807933008118712069593688587700297059528096881852237287082916303056033909240854369160649204846446487706768045927304446023014067633957346812593332631018236341460004342827532811027512519251823229996765755099293326525146622304111187169963297010605804990024093150361356328255069816005220883027124314258878081744183485922311514375491152407069265484049693890841913114717691670606672300975115661136288746050914853377232023458266201622257007690080210059506624245874948830125586878178736997546431102764133155071362435177402065704766597754613803130553635987149241752375180031243393028228414009805392848103269167624093902882473304473990278662175871085718743285581079447233262274772221631852976319889106350359477529151678977963918053686943239712754902918988599912472638526391416300557154011998344130846375825629128983839241136576696404170590066891019337011387133602965307245118117442724493927836508334735887358)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [296214573077765996479424124,3842681952546502449131768653502,15603882788477401659684707829077646181547493123374509010421860666391186120372059940546,146232605647891251157237260398805657284,3723878398533368230394339829446,257528946850100063522170570,11463808176186716323500622811608863042976458443,769333376827154060578396150131206727162063207519266511,422939871072433820015113524020069980189000066991868448039809361620,24015492190628864643013307981309654,2495963988745284914326689162967,11240615607935349010959733885431475344603227868,2228539928253725423486414694110,2495963988745284879138558977759,28383378316376125528591925195133325955194756918435150811090380085609670372,3050406366572054293003138377446,51628696580425821138701490059917172816542223797954845506578151,2387020430027470696815352227562,163513705180270131314024237252435715821,461828554846766162560100079,1862055270388235384555915585264,769333375801140109032858692385345972865872061552437079,2337458099824367543776212199256,1904776275515090264042501660616288020898436960264710967600064147667531525698922369,302259202175839142352955266,19428556642349157992019626492439227227128835335852963023394326817843730355190190024604,19489302076985106667746568990459261501382245400442974319900082037340663013205984094127,1904776277061405019386047617301140782332221592656458540098112365194817672922310653,304683104094883408097716222,5040540157041953713064211982199173546915276799]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2811026548764917092213105027371870179649647187378796469881556542433682865754444112332427684753938477273624961100659249223139519043346629552739207940552930165116998386283312610737765345785196325126379168935248537410630202742327434858407519104498832517700524885748907256513894481422671594582910523267193468376474181641912002190354388615650797895626977681301845053631096090630695907882236004842070782958362541681719731731339653696578686802394202422582673431303442358077968931313951742479526434384399310762550288884118337575042027803950785609346662528820810213550784892795633235931392114711327886722239513226718510495887670313845298848357682226648891965629777483996932154936125093758985524327859885789360613384480018758762433246838082705180694525817048677634265380178171922359036894769325819033613979245084107977768572524817164198098572421798264980682768159627962799684051740841683977574414262688239396052207721037770479857715005141751671775115160126709508466964570743642429857297853522769196298400467611695032333100745503489537822652038744331343000309554095181367696559876814997001444949240183023888703224979341706619147296015676317381341451866859267427098218890072371161812719564638527977976905084095528092046660744664784603795559751211476283168745737828059355573715843560318840901486856907163801622721512690314809834606803678550669711585618091180058614246965184923792277174226547503392446969971322618228298858864982187447878612681209875409764642469811000870427207213617833353503904757160829165034686662439960904427945667645855960049625568161534658547427114231195063885402738520970220317961771806507647095821556069485129517162477062055109796521742970719784028966934573242633923870641599747450865511261977424651871638374262085826819399917481514256957502406767130247329927638160298219084188154420298917851199248648012210769246560188036412737649804070753351853339023216893663515166267920245814609613452768105642565130715063684553999766676184409282669761509642701044987183280299986664640761218813856617710752385573093253746274690560191946180438356399858761573952905343907451797046928164739282198692355751440077117047994572685405137407709985918098556622783737783227625253476195668764592457453809893390223900127334772023598970170620479438647104968838474895996345118928734496861708506766253934766462440579427038568466856786760934612661649548230731766436738253115215170101138580237220047855790489268091806292748886623740701686290586215150468200663177242476030707758207995919824623823023873573535961482198646585642948143454154584632609339793660269128835494655371745920534907766092076558225085874447899517437950846146110661399929557291956407984947438526539778240273090654345794117235431353410283971581519649699446634671488035922555741002941927334260346817784543052654841361891045735272379338709421647885097819916871751477397572337732033853114833876063557926240035103756366284446347570703987892021365661)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2228558062141019636326159919126,2693850619857224027070871644564,769323143817802384360789057365980567010241114637904281,89890692171015211837090724381054326789811535915427,6302382007718293026886354889167291614289098448180465674687,4716004358291584900303091323446723099657446124379457196068297980763385147545176354375068095139917745939065343]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 8296734609437431697276338049105861105242073512132687326400462107786092234147761558195423510561239339394188529124177327578577129396927617393180028709697349935682083540911769117997180154502276177709212365025256452108596111617787656041039659058406586446307468437089278589385250544178261877123187381651086250004918061651823935583779782140211069258072508888999055603571331084433761911338751322514068902964186295251709724544826538810395283280366560004458654389936527861840657214278780516712880496954195960741897006854878036120437251865345070262997846852419734852393797561892741025029496159134363526723063878875544927166067540804362768049936724592863797964691467920322547757190889135865331821956930418497509620493866247513985389212565057972293246382781805152072906012815802492567615461513226258224752070712650910836301548678156045550708385741950340525943379487420031167066625493748186581231231312466817511566327857659173078350421146992026182536499414491285336447723945276134566495359659328176140839083301335582583840998596295670965670856612586783975656808684832851011609668833539804658617715040636188779360264034214989112869529805082556731074940015376178375513387411092059332982478991254386510408470920604244421502922372067069811280563547667665486973825191194315038038241045630726094683432552024454332403762135125036480078306887722437395721777283774371673762071668752486731877115034935298886845936429669107350170727675598434028912120258341907190434419962893610177705411865761721061250871070682127019832813244134881537287419294914869397176005556924060198119659424699640375654362919675658921329220148857157698989524521816304384658175386766194640232872923189067743099765192977654191606296232253743683409097509948321458592337684759218460363247604971401324013406380698998900407088403195914081204895908698931165245803129632104940366029943086769389329942706461537115659025926744915221378173030388020094568016743785727832094506849203318621113244509101467516498220942428299520866964334092798839535461727261223849833888054221651373789175558508764243486688716687348457825873811789207432579065776701181274123518017736800383709613809153998307392733092145657088467201577674487411461975853173223541546807223564517490640252262505584475613570050283261832573012362019251623584154065812849227647808013369335732799022094504800533088792506583898225966948045765877350216988828450969282702371135479374179540829956032963076809169286470927738668967591417875331552753489410276840629794932536612914385398191658177068966021791393755840002839999485992233738650436412162816365757573988821302376500809265255022588521240231503878475422661927767512550593455325784793107138189420456787537213989775041276719742665613253426101146953273557327274053978824665335268508869350249255757773518263954703280)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [17850382531872038398223483368843792,307093872184388361979374098,3050406367162404153156858849813,24015403058946036005546125238118941,1812555803146926324958976584222,3050356800613450073412544408095,28383014320888389991840979938803598677352773325046771166197347134667368996,28383014287977294411014581259974280889531851959063904805111501149475842599,78947133719417052723131568046254683778300128325724178068154920,78143664697287557585360587000084102477039026828832781650504233,81357540785805538136444511184766427682083432816398367321106987,81960142552402659489772746969394363732989891671611905578150444,79549735486014174076459803830882619829206587180937716325198381,78143664697287557585360587000084102551999659561377772594309678,78947133719417052723131568046254683853260761058269169011960367,82161009807935033274215492230937008983344534313289763738757680,79750602741546547860902549092425265079561229822615574485805617,127825732570986006955552888524084717851835958243483195575592542075964171148344436512205362,81960142552402659489772746969394482583698947926697084129159733,28383014287977294411014581259974302670261790930309479464026159699974040118,127825732570986006955552888526495296587656573633656371544684779490167549657047425712532027,28383014287977294411014581259974302678238132559756261768099615879622502972,1548324409729133041352759342876467168253908612118657650341827969648407422511199454672592185918,232513653047109995815031449686825055530218382408575313557560858451700919511617,56377825827973983316546,24015492194255641885658020816923204,308312980876996044913453640,232513653047109995815031449684632803025220702499527088887791326935354636970569,32765309057824266594894,2139382853850607218198875581007,2466273990020326920764349262416,499305255254859253689559633,31732093114755835898450,299847252377682208361982547,28383014287977294411014581260509602238083224168512659601532908625360792148,769323143817802384360383300179559910559117362578369110,28383014287977294411014581259974182860293388644328736310161049499902028383,81960142552402659489772746969394482595788796760927306262030949,222469064811362123680361063,32026574493789018434153,2337507670653596706383847402091,28383014322533894573694092737793875129268955157092894992340235308074576494,37193103907133142903409,1881890116605854540605524748914,3763492480381408787072150284915,696967412583883564673603673563082477546101,24096770406034376672897843399371387,51629137972066298240822749810159489269118568405092208542526099,3644649027684030510063299111573,221260138991747494505654934,85080734143402544896157597950016793239,10385831793732464303987615941831320,3525793483219698919139366251162,10304702155319186526508251350575774,3464741532411204038951264939743226054957186207349371258664592954665634,36749301304219057400483,295005499630151181096888999,307089591692866605198650026,301049243086313020036262572,301050276284162521898298029,5709682307680071542865517786882694772717398707,3464762926782958611970787764410071577254375705597309482926070421564087,13203380631230153812631440553786947424512912056,304685907117057158765914809,51628402230521340990916695200509508266183786900039541462444730,301050128710209930880232125,93911516579321580122166632979245674624475173530307,1257898209219372878658545167044,2337507670653596726175056702149,297423793973223808626895563,2436554964677522463775326415579,276872350007501119050230493,2337507665930563710560560655071,37635303532075701676770,6302322144612521565110376129201297636273885667868852660963,31436512846421143694052,422942081421414294325344753412443462216359301440287425148218551014,18700092839518404232685537590812197960977273724398741890149980767864590703288004061927,33207976850400554953448,28337441823216415058665,36749967916137334844138,37339507038180726319851,31436620998791220079340,36601799402593059121901,33208012896797813877486,36601799341020407966447,272037974948632716422621936,305891439870876066513070833,372358007833314454061361906,247857392611126455057885939,259946208121448173377923828,769334106551958774484317724903120131368474416057199349,51628402296375509044352390107498065951595899098831539676687094,285334092911086967051561719,422944692965566191010657611749884858321717467529463197806405921528,1257898213499882300444222696185,51628402314331517937554290444334216494637035057291221517249274,51629137972071414968424369809734666298409423605154337923574523,51628402230521340990943921113419980359899077204832242892057340,3169280050826692272139925957373,3723877190198438989235613903614,2228549596708515042955090209535,9817855003816565987181850761931520,10304702149267915897954249730960129,422944692892006405048113702870913112229284263425468885470956268290,32209664899880449968965264942967559,10304702155317857712344025053408008,3464723423825353321657053376461704210147931113496302269842245846084361,85080409446521439331226377345578445578,85080409535653122159773757137777601291,84415389889574636852173257515528235788,83086648671663730686843616574586759949,1904751845761925085716737635837468394850852303197766200301159911268736325183023886,1904770848202807804969561251794443906371729884564524363643250700640704178530069263,1307904922539311053391297684847347877489577347766756985720224650390014551171513008274087750417,33797804233626825141011,51628990840523947605390182233094288638621935051590887745563413,422945295861604856686166131357429358571558698966123137202110901015,10385831803403871311273408169552665,9817854989305323991041999526210331,10385623761771669292130675460713245,1904751845761925085716737635837466933572412991045855324988313069944677760476850975,295005499630151183516183328,31879811224315297180449,3723985993964926137242087631650,2466273990020326973540907395877,3525783811222792113367361432358,4468072241212074792,29856974733472189105285962174606122,13063109871087663109007684169673515,301058835699517911549029164,422942282288747650565369271928752302460626479236833937156069436206,37488251812315718527793,422942282386848326768242622907719297871132387217244145799765732150,6302322144611763198212838054297033470722586068686575282999,5709671415985387303434368606771769558005459771,286548627387671304760994620,422941679686939149269204223742930585267733041490637607924638460734,696982703330828668123036808334367241251648,2466271569364566445915294018369,257527913382008192785132354,20690415101969077589014306567629636,696978713942792017952130642326770531478341,422945295591852716786043567680991283726753083314198419126783093574,696982703249649508479343382827343434722121,80427868191265308566957683848541907788,295011107998866309462502231,6302331124078447445483464198611848443412162945392340937560,207957673241447123949759321,232139141112791500972141402,28383014334052426474942535032432628168316793769035760276126973781167352667,2178967920445292723934438009692,1901671768758992858270928251741,295005499630151179220855647,295005499630151179220659042,28383351381112831016027826676347204233347271522710177700468040800262204261,210378477620868030871776102,15416493386689754300513593473182569,37487243005999187536748,268409131580566560356215662,166168672528053819742415013560416152431,2525695110135119783458046684016,307095495119478693920287601,3464762924773918239756482619471419903251785229475204983723974288780154,307103759981456849305906043,2228543553112470649139099872125,19797810801536522675926034792065918,304677643984648195789859712,3783299521305122776650426035074,22432411854889262754691,3464741532411204038951264939743226054957186198883495941998524065033092,3464734949790274874890284351792887852382437705405919205603621565803397,51628402230521340990916693206261757455594306839129147346267014,36599511303498198395783,2525627403647438611418224438152,3819448341754456970,2139403409131369572242070612875,2495919259523102728636450876301,301058836564314606005332878,2228552017364383643786481019793,15603808676111762531329738497116352254610415832216208319350019755804675942140230282130,3723878398533872699523302992787,11374741344233143026665970424520516869722549142,28383014287977897110905794348358592917896667479516057791767866238762789783,769332645050321443581399471689805511672014470286453709,1350403942564537838235371818387785034738638,276877220794718876200479700,297423793991242609478183893,28383324416228846430097283815619141679999677017610669401151747776509684698,1904778990275605342109374856547571774043621537249518148198525569421734323514813412,232516966586377605237960797918404757557348056885267142911340725050612024388588,95651932087475020973069806989561726962728058763965641763928953699401941507797297217977746893402978921067443562925471720332666931865581825023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 320484446383526024589913620185236349158695669709796838025045469361719684651488370781088085647295328015835536179918195671194989168979478816592828235685160729661437819319714443685328939850797457713488470790157192892008436246588931036012501986472796738430417663432762528740082354061209231254313634043073514563480388273381646148472533677762433495244483004035525711066730258971032352287710058909369798285287577490515693775712893289961543177993771444569265382301111435901178937562567363665767086749599422896078343745286320365257060209081895618346521331416940947224792913102349439494087370362565733133750841962807160321050587563239706271725471495756184821227738592133406701152674001823388259830229137065678068736315731409979986018902398280710248355431184078539260632080027660381007257905119107952217391627035705662059161500184756088751728688750664229243585028826444902334014584682958308921342344632640293237903305426114951603720933586111620466046975094746048840320522445780909610041272667821005643435169827819146332705419462772003754516209434540626455337575398516048673777758680833221062867078584870385716657278553789836498928694569691793034426781691088389137645121342639974913281514076025002245728666376925199342809643735112571178122659400233660944505625100375597391512871800231096089441210648254563950302014938917633698293565330278297892626860339437387915173925179639136638334508060900949672118039862322633081365083921802112636631241356102770724386304094135090882398191738392500714413228327337174139911604247128881453322928817008755434807300212639641654773023774161218126506142963519742950807593790741569632832313246458042149480590809232734229731658951559742080640069457471755874121557010501227073617473925924408313612859359090098492740134085721835182289430580909446569004149627021246373158562092276628471939995704456706721852482152595466640240557310644221124518571384161324804764649517724779679869334610277752528057028466151929821599774676265285775169733996228891318701632602954962970752167346046565991943478153425444429094568173699025604537673619915066197995800586834662667264606180653737452271619620825501763269744875121425089080106610167573396803931113555982111204235441153054885944465371905408613627567245117450208734930109981815967613975858705373829336021005994515288172926461487695321281933768226110468612613856089275474355306947554685361229749817905900826310038421748361951684035993627329130485911143668006350623566244793053363490320474640578785412789759784867752548992348450828193743522802475016051847693330270962104578364940268097435016156437676560062905252601716778820886731926029570667195685137981981139157336526372760760409454143103582554807791550521050325414772721615442401107113142509568365559352191889522412962303610941740508101131911558696494113055649776951343508729246637443845478305336392219597796709414857476938747202813915627783828831579403173587564590180828238237531211535457306487373996340668841929874598085665409261500020837185815101186436741230587593194426585099203460467041396509261123848594506142278196378670586935857580692599167785634063014275178995703011099582665220045010898178498772183341531421847784414030066917503555186368236313154709846778991948939803500735962309936084656164020402123477867561776751749780525630524622513294378280320673358180743567610017364712901231677794437549953945487236290587723574013957495999001440152873942338182133932868759352281274428554891915299947418468738006892081535222185246340021917575181418953933954437584460824635231603158214124002450781229349882188494460464972260748288170227883067447459689137374628821701947227987863554399925063350144291058237030430826860953801329924340132716430539881148100415143478774002666220351424355751656789014627776391190045)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [127827007729087270978355003174889607032055269152683083019044811596200884410215899883416643,31731822944967077965093,769334106551958774484317804139746750133952863001685286,51629137954107367281026480684110152028738063839434083262573863,5709671415984738177134914958935709228513504561,2476164204180808097878546820402,3723878398533656460770491018547,276871612317904150830624057,6302385000873646280575530396698746924351137358663260613948,32026880723170248699197,163512407106055497607063043837954633023,232139142680035375204052288,261159413982044247963118914,1017791214228106744583190388724490879445228463275683139,3464769509604289099038902169652193242305588719525482805978383156292933,696982703249649497591336151901919766654278,99037790298999862247746244796734745927,279289906697023172663291209,3723878399419406447471489756497,36749283285416058596718,2545476754465199105688238173554,2505885652245102110209297263987,2228539928253491229706305449334,17039076246625870066642097822870903,51628402290386275111524782349721575599296314641791315015413166,227305653713693358209019317,769323143639396422773193148959923173970507717202456005,232513653047109995815350253671638125927233607962168932233661452697434385067519]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 26779287198786463818040829921986586194676067060905606524836818089769938291580953338999913783296334209156022433044430816618447553249540727156216380341507946845853849244566803858815737750459172816065229569291125062746784262640611319283456602231050987969175102565182225163425948280648164215965418749557139782004189061486753198506796855944787761131917432915295734247850998716633911685642221862188313521680853004412440891040959173800940352509240377660654525608439142278357679456120664613312520816810175292096800270152998636779803100361857735858138601805030987645494566510583131447365073158364138238200413704470931179388615653461636505551193939113043419847075556477469016227975518889212321456202751227655019415821679945340504455423723097872095742383433674334935015978586740293542049036899883259464918080907815104168026308525732644351046134122832507744575304694640047085014456163545003411637962131140788477687211203512629686666999124251219963585495888403447258890865142940938066146066037239002558262497993576639539484589719327822927052485374117671096354297896090325957743469066448885203724060674730587689227729296818950934011486076950769543083356636630830078653914262519829700170895919238780817841063044054910536673827942749505821312352789776530045843646727188097473465245091277914686772558448708711987640709178030726138641769083436159127648560183971579666621285313997292299129879873631182576337776321730979888882315132284429336513331950274602595851645152574159280197792048607701375970421526455851876308918545485840929829064158397624129382774040910534987576878814708991191481647663519084157860461751801782752336460336860475702366338134636871930362637473913647233507494169739590510472492388677333717760450298057447122463848736950975894334073407178053758521221456933015332349088377095323526720263610547630413373930960181746821933527389876753318257627608358592083986045484209521649253979695793143528244825260777641990994316918244605479541800805134159941704151512968669115335006074424401150214870094571341111783897708480361972791443674435257302302392102696391295206701665126845042615698453314024624409398532665481302377100699833363102695070195426822828862673919839054935435987689514029724914914265424219626187122807711435992658126521317181282197156523508515255878136155895537501739324433116707208390064999424814032964395432536473521483016842936411283378858252288345518562927656627236723510760099820939441600516958963786580875542461668642272706978068137423550510259624775615225746933814693988563286004795705111079259710868983888486033151288324101888998521240234870635034194987428530460271419866885028912671989116869538155004165599940860696389611160273306121226993191593322125988496139209394091469242443423261079469626524964294472129977616082502405861756670980479612060282885667162188854315786135960035892794905657322850019931039184835506273644351407611286544772399729102926859098129316)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [227305653569562776970374698,769323143817802384361438134098259009486013573151108763,93912854803705905088417689819287087004761585921954,93911516579321580122245865978791382993892504022947,93911516579321580122156729458635450920416908193701,10304702155317857622291826936688550,70273173419733859251923384642598842745902279643876036619758543799843362886360262932028777386707038129,1699015830420765432175731538121333620109857428590644725936572674288026020875593788798643515321,8578284537493629165985845845820625089646368279088663197564092714358848731464384536696224625242052,38633085647858356300480390713725336519518256654617906747862101539195253674451965342125971497249576514890771509198,469074434423568045751545807,7761595871243319678591300346493684128935194579,2297877871589706013920465170388,34092609801453159198677,15603727120481690302198098941260723686443615268115683358715224074959461894196969648124,4715952837873334509325043961906493097018655931613669691320347886290773414437564892966646395506318587431006207]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 24335989820870671000122338128218096943462508563661232820632640575156838163208545692529578467979216560861870539233356166983477016736624578862507166688362723608383510624559427077178158862970527152872993559115791992614081098071423226285363484629502530179193995278099869268054753390691140030271651426750315461675632273211512123224594614761616699047576099384724615261097969627077834838018749311892467004478832962642031819219739627032878536163030763597578271937470683398387775785535335207129297300242339001462075394257031029558286995457870259630611595924157016316883824287605310255177185249666437866884614379660794830468817184873072037583160850530761126558481270392210280743162992845966539259418744449288712453810094796155459911173735513113964160781163418107211027512778935476130105719233751494298714911787391616967769330032126227906835820771085480431085368151533320057941097372743248072873482210320984520522786619735071300244063841568946788481837137010006860798337529248152663245222988122670147521476262206765212804111568659512802879912106303163176851889475712386556139688081270260528637195114595352260920135805359285762224927200722567617717286824198755714436165216495535077060240843872518917725541730583864939873406832161471423104876003924308046611700549140874855655952644131915915040000445907407957240485081043031707907100047588930134464209928521811217199563471338961716401539668458686443683706685042407008521020843732516302704127932482852830897704819143038101932170045935755613318717726059548442251251358250133056165513501307496405462034851163963857943549332662131218160927326934062080146588404064969499659037193982744632195883743460763474610299988227325308986567279690568187703294784493974601771881061476068376041471346141238537952518589780359729577119508530919461311575487347989660636414773936237884650064015858561437011345374405760987431562610863216864567736955447099163556847909955210011028938442272892349237354979402358526192098121984184730381406917366999098080458047634717530409371377548584689600015725736082749214214099587429404684045949508123516293205541925414368077609157669647498510410246572051747886690347921542734658306950950057215910965953595791376550720483092063963169894127823863347249721034601145937842957162689553241836978533188102538052723381581843386667972480365597665082857814226615232024026936686363373310586506299087180241375696262425089851920312247451301485462474698477175835135552515206841723049151776772368480566409729145120768972058565083425089497380201168422713368743661559554384746030655973232330707615845552451014383096050176915470624564022523697008964941940237097817166061410228375152016656312554065329698063830442184714753236498722674727683281826061344821726558156391952906390338208512244819852297334562386470296435226794063636244855617037967666841469006228695739819728156883689032)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [297423794045288006172782864,691536856232048340511687632346929394364689,631607277945756658586032111525663819477267,84415795567535306352132763886609215768,127825732570986006955552888527098241690135032730433357163936733851309649968798105096892721,11463808176186716323505460138993585313943957988,769333375979725743034232470761313537518739105806332396,45059722964655430098365898399400479387260283890310522310690601818161197550,33832327020622881016240913838125551,1388518230497209830032462206716756895019504,422945898267167115188819966444826536092618103449398471026390905337,304682955638128525574451706,257528799168047884085932539,37488323869908682715646,11463808176186716323500623107549553490157416959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 713329375787066320677485570251006834827311206381281806989755060858763080534308888504480001880920988432679941558029196351979967730510118154452488178593837752491023490692276312333574087762565639164627849937183206128886040904021770149543816729631621698890283861167641764979873858703598456403277024390594325489527100731003164833807653623310434044229099012843664528366655266837504260469270605375949600638643366748146279628799786499643459131097325229604359690053457928243775609290638171760518272841085848874196017632650848850583680528488540303007155773406567587297857802557878862240504180869634122318267431886660089691049378509699107394289614198367251270026413583739938981559744785878906586077068664747612864013532178547723674980066524046087993790909872401091712079380373190799263104145012774328742687391886024533894893754163583836881250730163642457670776111334660825032706707035772821707034956407296587651074192309154384937421737856946545547426395173537241358213302696830493519647323805679551578456492498564251768030290834969087922335069895393513367443137860381766535482331091200426495147035727052421298453971333991636257204313840671073580255282135020944517149483234148383790007677169334559642504908871817438369823924731568640031153043399743208919044084988756853820103521720957364513783749924357654263598658501907113090179948601167355356823232017140080944208053402009906699166140457225190879446252199083420291101345127382892835475304046759046467143570530743323010731025619618825229767606505750434477996420450537022358039532323546444155368725821649726334376968055511523093897128132705310212403536376982224180114240293222691087581998280113078018003387044225002310438865089241012442359526303232191165792216546092016441213331773009029052770472512059797905566236760085171777349387539391131829046987024281712692657442589583998524198683729344015646121924930301006757256850100305259480611650376454737966784190883069123542809180703712994522077516071563432845064635540561081872207660257333834748943591150607413844267240739079920412678830605692406937765255672307880686566408103762872954268621748117087123824101646461757085189668781243937424907652196948101638405600964621641053169075790959515489519364675433932055380943024010609835928725464342077492685381211597604728596245141139897980723729845899479456454876801011989712488044726416534123725618842752794840546511610876749761957409937073995232542002279510353054552116643430275391788112977878101593783071310387738599111704688795674087711870543306738798062891039672049223765830866308615847514653209015562294126889440279581141650195401158087891229237587777075681341935496146463555975338200023476479739654321362477571544481296166222355601021587196103259825997834749222858292095814164095179101334344763862177146465795084306584018254281165720244809128686828858766093630585546485083702154)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [11463960644619764522207656108286939903447839260,37634745028553745445485,11463960644619764522207656108286939903447839342,93912854803705905088417684981960044707795709506159,11463808176186716323500623107549553490157417072,769334106551958774484317804139746750133952863001686643,11463808176186878622409668793504906609647989364,11463808176186716323500622811608863042976330584,6302295194155437132680260401154999687632372129658794455900,11463960644619764522207656108286939903447839581,51629137927164583660134650175834238444342757654199591366865804,276871759891869937062163395,93911516579321580122117102073881640745849375208418,769334106551958775149256340392903741878723947548423139,769327529973176428062947316439761543358971149093745636,769324606791316123615349480179871170835164926187975653,93911516579322909674780022474051956200169763288038,769323143817802384361438094480550975255394412160922599,51628672048512487144885082510663181901234512105154229984080872,51628672048512487144885082511149979543599517363784781495841769,51628672048512487144885082511149979543598484039871879099757546,6302325137766581223128878997633636595105754343461916816363,51628402230521706544813664593948192435749559640125457594364908,51628672048512487144885082511149959731722152195328964014945261,51628672048512487100261809389821010309295864421657162825380846,769327529794590785421185847939082566449737097834443759,769323143817802384361438094480551861131455514446967792,769324606791316123615349351430479126672806167516066801,769323143817802384361113645255161526184923320129205234,769328991296228116324104051628750986011215270465811443,93911962773897963863492027181630361455672172000244,769323143817802384361113605641080268980696929319302133,769327530240807161809077692049010547643697723134489590,6302385000873646286022707940528386478518199271072644510711,93911516579322909674780022474051956200169763288056,93911516650103635836328884530583973557526108353529,93911516579321580122117102076833480160379883795450,93911516579321580122186443647979865126068171355131,93911516579321580122146825939207404350435493196796,93911516579321580122117102077423920085926665303037,769323144397648984771206222074544502183619129905558526,11463960644619764522207656108286939903447839743]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 78729705895211328457343847105232333281766775815446185655517938405742811120491402008369716153466041005802439324337716596584445270194123247504538249612212814717134863966545693869990900510465290861403774271668986955054298866265191417654653971797236213397291359723766074767650141639636615922531702024560141409926248383614861528773448045911935318903983225362648042547717921568167315643060377624151204084001690644159955845533383000530588490613694951259984786109527399782296536552518601417729201684227286884231815446167669030186546078025115850828193459940062927340619584001450973411686426229528432707291898517065997811757985993660174394093963203068889321160462829311639475412523153128859095442887405768519057805005324443205554334995573089481082482449346085902419863797414262093605392961571192354283703139457333747313093107666844275069018943644864236405316820209957429573930942984887369993707697460260965157346054714233315173368472009776135589562874915966375799906072904948441824107268548346020228376570643899155986254633587429573294508175388794333454372595657614972706309942102018526038548945858330795324628440001850193956992915540925976810990429982047658490838736807738749202532859721977181919377149685853401898355105903543436847262354352465284704913568371909953466449586145384768501515367253496367997354712767049599449029513078510854765361215428903473983560635853674095648058126597537082416398915113651484502354578092318200067205432001586053822237215259127971665252147199840307848797822382226086005944635478068508469022608870330040376795958022637689059239552115039409983469749028496433074599867557585060028003315451862300235363202265388716665339456087596533114354959218563844768565315878264849204603941452718644136919976932157957660684960698795425632961328218058148017847594062535380929920875093443147760177161527437949705898377114198199002516701965146294941748970673873083941459059282663486936911715587115821950551108901436433435436349357243298020406821772402912509763981641936507325832015301222390303854186744491560842749254092562878099201520591040765445219794770583283252319603526624457285360443687382823287019061075202182815747208545468851045463471975078311816080480269333298791340973082949992205247904923023278051146300154953828744072909308470227367471855960813840120636063351498036864930506749871719354336479944505155879322586278434954180629939481981745628456323476079297883682844436142117305625827137716139531314652099066417649283443243981151434931663577580537013459751813676540466480770563353219346203411587821980350260133471844834977788883580920715019475298560604387871993479386902761632003250795937896829590135135609856368870386547416995805105492160353089065289185017015039591329999516310167370552801853571995129139261790951980634699501066098024088619205846802263098765160019976400482514602977971797775401499419939734984129085460442180970962959874966753861785375106813500664283450111574591484012115552159549020096267595562223761334174488938922869131763987857645994288532576461164682762)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [769324606791316123615349351430480012548867269802112000,11463808176186878622409668793504906609647989761,769331914478088412131314267083734376153407224922027011,6302322144612476822059191034188035339843732843100760224772,51628402314331518071380546353952200428427480495608405872129029,9637101284108526943741646490021323703405777383511252153353,9539021569493110056806712280283703915654178079691501614090,9931340427954777604546449119234183066660575294970503771147,10029420142570194491481383328971802854412174598790254310412,9735180998723943830676580699758943491157376687331002692621,6302322144611227953102824292601654421083943522871203378194,769323145022069850330063670041173162290149005280457747,769327895616216494534807242970218726714452637117625364,6302328130922514307081588077866101909144802955296538670101,51628647540568512270597494197736911054227077261229795560436759,6302295204386171623236607314577729355231999258450082444312,6302325137766581212239178317597629955461609339989492282394,51628500409016660224065680575906719871112432739207422649087003,769324606791316123615349420758748989989006551677187100,51629113443159641300489801412538375118148536320132452699124765,51628402314331517982177565559018332246348806088974624171013151,769324606791316123615349480179869990081414622191334432,51628500409011910165332947041464953021144440894197991684224035,6302295198905540483245722426108162646287718637939687994404,6302298199368401923589413498263220692502474949370005730341,769330452797865447891960831180821951171174807717065766,422939871391204865502185291062116171421594493111566634578343146535,769332279674912111520608585786862846524949377632744488,6302295198905540488692898915014786887854564349186021831721,51629113407228256476253019916672530064776168362541357018166314,769327164419181452695456277207205357824402629386875947,11463960644619764522207656108286939903447839788,6302295194155437132681590115958338953371896567670924162093,11463960644619764522207656108286939903447839790,6302295194155437138134749023430492337432032614475634095151,769323143817802384361438094479342049796067753175856176,6302367041941526758440472564564251481509057295373363885105,769331914299502778129940498604034604676310616174277682,6302295201828543757907528262535339352496424714239615480883,6302352076164760489995254935217484354742799046560254833716,6302307178834461684656941886918485007622089551938575447093,51628672048512487100261810719049006094211737577665802238473270,51628672060497167373797075319167273352613104277225442154689591,51628696568450640938155428702240221765558715324636290996286520,51628672060497166124819227931289424700637222198348289462809657,51628696580425821138701492054164953353408977168461890734830650,769326433668428124781840582793885476518046421354853435,6302385000874582966325030539042265434362366265852379313213,6302307178834461690104119430748116098718694920089473692734,6302382007718293026886354970296930033175659070599919350918,422939871072430825397589523493860377215316368698048897897174545543,3464723423825353321657053376461706868928421446871250560725090568844424,22888972638380132541855627327400374683733624372721180820901681577049316526004263269516,10004900213916340269747649776537397916034374754539339560077,9612581355454672722007912937586918765027977539260337403022,9539021569493110056806712280283703924214278061395524498575,10004900213916340269747649776537397916624742631288176161936,9710661070070089608942847147324538553369944719828924544145,9539021569493110056806712280283703924804645938144361100434,9637101284108526943741646490021323712556245241964111639699,1904751845761925085716737635792564121661125991396193075969799221364334754282419349,422939871072430825397589523501837286920595529206285768761044939926,422939871072430825397589523493860701773488944085186308366665921688,1904751845761925085716737635828484543974050485257493915919792739428540183413404826,10004900213916340269747649776537414843505092942132040479900,422939871072430825397589523493860701892348119016794015849533191325,23071831609742835780274262173123168472258874954561258112517413605896732451332969084063,9612581355454672722007912937586928438058190239138181330080,28383014287977294411014581260643428487342320717444438230901262785491285154,5351972353300474430066800084296895866898756123343934262363182210364579,422939871072430825397589523493860377215282518332251709930478023844,1904751845761925085716737635837469126137122999584117160860040655815441551868277928,5500454463458914806929430956958066331452671373328921180464637141103785,422945295297502812305895853666857631636032349895437281450590713005,37488324008449295299759,6302382007718293026886354970296930029190928011764622439600,3464723423825353321657053376461706869415367675895763278928067490100401,769323144709859417550634946056041458443224877844706482,10304583307029900516083010196452532,18700092839518404232685537590812171022578960576825959741663521774964495562904166806709,422939871072433820015113551241329862449662795910710414720485340352,422939871562844365713611017006259880021439115049598769862911767786,85080896432399606900838214405924566256,245252951054120384636087392799660193010,301057655846588688633410804,92816416185561988208390327280472599566492449649911,305894244658825940918252792,769333741176549441758588124451007621930102117142672633,2139382857244862179753859855610,6302322144612387619078396911695465568422169873901528855803,51628868207941717978658953044751469083258513325678075619620092,6302310171990796241919569102660889046975684629059131979005,6302310171990796241919569102660889046975432427479999231230,6302310171990796241919569102660889047861308488582285276415,6302310171990796241919569102660889046975756686653169906946,34683500108955326231811,34683752310534458979588,34093276356190658508037,34093528557769791255815,769323143817802384360626798086727007060201139214431497,36749337333016076432650,6302331125540261369470396735829726963578808309300659008780,301058836402119036642309389,284125610047548080298374414,3644641772358171363414600103183,3644649025913053013596536550672,51629137972066298240822749810159489269118273167115036642293009,9817855003816565987177447614854418,19960010633063415109118804873721107,10304662541237634246401288803169556,84415876746694950045612314105944192277,77100497796108037216498384104569222422,6302385002701995203648176030916350792305939729137016288539,301058836456188620181386524,93912408788801934475954862731699092881418990433565,769323143817802384360383300179566404533631437975631136,422941077085214456322662615449206786079001393464237630932078867746,422939871710032782036916645773973219726602664403820746103344903460,422941077085214456322662615451201114900029274336737956510844630310,3464738239995748855664623437782908519239338509752235089586278794310955,51628647528583833246040070338707446696882393407057694911935788,3464731657977544090769108672127912023389752983755710455092780337509677,28383081742151036512023875219190580857162302499965404076336398563710121262,422939871072430825398169440906902485012903253543567841339871900975,422941880554158763047864977300700555279240553093279260253221074229,422939871611923135867967221947274604221320939632441807984454317367,422939871734549717535417613818530696712182300850559235907774625081,422939871072430825397857192358509871399311373714082644544894317882,6302295194155437132680260401154999687632372081280282834242,45059722964655430098365898399400479387260283949735274072576408925699487045,232516635369952825154767062150486884303767562877940559479660733085307337225696,2592647119902595671386118117167145510057647339329253176307659621715103108600905742982903773905176116348146813911375328767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 103979616299076148028701608403640846728325812264997250195636423524826509569017155204825851888113381035922656199028717955540017211339870544204393155369986579040516581729433526812586840686622775961200453619574329584239656067410990999680395576288386967497291187337320571177268900141980819274903762399443144239486281066179275033123408304391699888386125991701734808453425092004233389003196332376241002722279888627558313505737668319892277279564978154005753296175681436931423938299000606432299735186567596016047211489303235211763259046615582172034482687315787911160339104864047052361464536386208632510493777995490954345108501895702594657510487903263085279499453909057527450568466473788247249730341471393962432476500801447459118766679766824240260152139652768749502912652823485484001802431362795932439806130128101790966029169814454069597747484716874123658795418708416002161734004148633443917501710889695430719378390031755872578789234393388480158472693127295205685383461712062926522230467683224098603823743754031520040172861496583235029524281991371804009619833832265599515991520081937774919547332981054354909611972353428792551498207291693795116600505401904447840338534366829949011422333651520788086623963709469801697243420889000714257285891252981318094935692266268362341340072099729805464575390811954185332412107068659392295044830802776636883937173055297048904483440505435838766503852773153712505203581576230640683854241181107399296540056655613554945894714745413805276668125490788186258838879529161575308380260261801227320628642301237988830166825912911601859412096706640388497245126769306962932005143399752756607989487344445125817638936542355922098064273692953257161296958012459460087476322390994559018706594947668842500655087892530416172127004596115552343520632146050585191526039298291404392328166592539121119886110537404623396334572382734150045215135655072113988032233289015726921395167975017586323655549835334109928862430802845362782224542936863482847353576446776401836266966756913410317588369434996674296403286466359249989994627450088158403054029224430407763827915995752384110489376614249652777933946103039952610799157714559659901110862630155082251110573575808468961033507938372486865227933203938388241322580435127146467392053032471908778044186851544230511086178377983933033177918770801770437815912425905136225470753213347341345532719517993520579377241236884749731556565078833118495751795774869391476094000782120473838852311105201346085968182780131946795526769672408663674326879200570358249113620399885889860447770002681636724222341247981014724465807537314003016403903419817600257039366854548231546296987618995814009276194302841178182704918475164903151587083684514097938754087680011010771297238357923962604094456541587408865465216663024991263123279975814835611347702962306356002477424455731387828354448219162427607700438600275532544775380520688351977929848255783765399988333278190844394191136564178916532611671552319647939132938863403364322575688380911455021084636182647859926359561511921860647412841719499614508278314836294316637486700368646135369721155035532698998075114888800584030321986375122433813513251019253110690537239195979858398532308770904699292786244778366814504557806796548620669015199603847321652310070895647552444529277498322330082860851897788615842157281615633566599820399146760522019742195207627982091366323107860560202281919690581015538253916436030820386584319795589160809581982098984201625235618828071258002)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [232513653047109995815031449686825590758975565425464925761544886842035551385164,422939871072433820015113496792162821966081252306897620844108101364,28383014287977294411014581260509558677286662030840159581604687723993642744,1548275167746780411570974276079654500591739315589638761183629868241905924880163871327319635765,6302385000873646286022707940429335557715950020452265801528,422941679686987044139450397743257160616907254829867972144762500987,212686864563107391414068152513990539181,422940876217905047152653432558666777371589380408311933757851744254,6302295194155437132680260401154999687632588377207698929663]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 43672812475762076402557255718096992900925629285068892120757888495825942222863097845146167050306753622625608296496708598364536499713059003789799901778608719300773342359160065265332613779941586238664105279000308507001289801614943385516050048383507145152235359886117711658580875323156802401419499020670730425112810809508938755979850042974444344725314275952946706461335966567059903525667785706770030032502989176486478864958301693753425314718168344349703984957650625782943014270086815392408682373405250239773132038908724955077392794599752725833000069201779377970314459799088352961044104127011563995855517163108528020174447190677119970785939063720218980330810398695482525275578202318607497372293551125309223529065519703975575143435464009251707067835617892398865308529336287405235629172567176418509121944731609775546893825649607808649574038990298782818282338632176061125167329994667850164524235033258021777056515449103503569919427347347613957164857214676191000962267505765193470686884824196310982296441730486786025413236625764847486899126531887060123733698336841868061528728969928865876417072253446013914582224904204495934450473244316484483999630685231940274867340224004823735605863346967254539847542070784414815406760685717190527168349339082889324501550833698283838881077394206823437385431835779670189971923473028000308344815058470887923461772714736373935663585022099192410525393741349724584223099313514068359273864248087401067370087584311017895748809688419703937817086856738921478795241442415095376543135312877310534049179342013871541613559930693430096488266817241742293813847747934360885604077235589665244632082134836780566791245446169286034479445573108965149459874930792843714210477615829430337475192501873710960787532133708337138557809000428770805606021618762785924754271262683087336460602231386799866314071357871632680096855432850068599675412080428703776534011620344777178374021902945964100499490080446340799156673265311669907980799877512488569767261062060254256266698387083764929861503375896305514728735896008238810447722166244685440104764432669603358004584987686984916816313869318483333741176865148210130085792352483425144800444061121172383751189714480425521377826205443131642844931882430855145025026919797306427793991961877028263401746650228816281762126684315654572380293257652418499141888480986852536127922838378173331911644421290986503662374031887119874022905912047469847170120718289966846762407044228212531267070757831170711113779792560734377589390018997577355734165639931298160476965293101202245222235072819589974616788726890433299628914684691589048987145555927189170879907389336295944693751545699820648803065095139567613657077637317345009895155772386602251990079525522192711720692633220444008556734182086450613734170857635177858907909222890494930000928205460464666591392727005272217689860354259185224321500549473268528719608018851234487721462577711132197064)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [769323143817802384360383349750366172806686041588414465,2337507671391592660293560711171,13203641920893782702312004390577990345501227016,3783299521305122719464814524427,17971592004933755831090739375753342449101976533517723641169819935007388075240210970638,6302295201828543757907527207691570337183210785645788444687,769323143817802384361438094476924198084780900788516881,769324972166845244374947400227159307492074217257875477,17282514684307407905583306899470363,769326433668504356007804535543485425557583626916640796,1862087911828140880508190341150,769323143817802384361438094480550975489581592784189473,6302295194155481755958699696911537051756542537849722157098,51628402230521706544813664593948192435749559730197450141775920,3644650234838872560057064110131,6302307178834461684656941886918491053875095686473841948725,2816342263349271452773778734108548334913226451296965030163277941873604140945291320,295005499576070600296904765,51628500409011910165332947041464953009054592402241341231511614,6302295194155437132688901437921853051448794397396320958527,36749301304219056879680,6302367044866180495159252681563559189714404310884610783298,6302367043769875817628722368404081591715898827061301917763,28383014287977294411014581260509558677287392356062774008100792981718874181,304677643588342438729562184,422941679686981053444015943690308812805660469069160249705891149898,304677643984659205938886732,32470161148235592415311,302259497341767511475599440,93911918172426841013872446051751297384615119206482,297423793991242603572082778,422939871611908170091334779761289987366508387271820876238986459227,6302385004163497009769767171559617119640532937887649675360,6302295201828543757907527207691570337773560639200022542434,23192514652790402709186793250341594417169734916152516206593902070671387760925046978659,6302295198540165090249873865598905103872960027529661692005,3464730012472618904783110226056174566949368547484952694511105010350188,6302295201828543774243740492892187384115099811915960203375,6302307178834461700993820110754400087423942902122699602034,22068024277871707647563658317740148,3050424504739119251528302049398,9546239215172788448071733138707975314139330933922096112480265632124712693075607985185155709352058,23204334446100956482164211436697724,2832481768008691151386056276094,93911516579321580122226054100835774612528241621120,769323143817802384360383349750367206130598943984498819,6302328132384907974220432220916213962415395657763444275335,6302322144612521565124333428844863542740704131652749932680,769330087422456114501292743997992676232810324485781643,422941679686903229943329710437494314802540870475162974267767044239,3464771151493235820661485230825842990184479581427668802006601086318737,2466273988249385499269261998226,20609156670632832178586603949406363,422940876217905047152653432558666777371589379080074302856726100124,422943688482168957218877790901756878058256950365113613532406266014,43292821979983711467503011564627386832171128170868539831992295244681754784,6302382007718293026886353915502654437227218411401969449346,51629113431185556913819744663613970791594275437185694296226210,2379065194944471028777657347468171569725357277132483883429843706858396154078214572,6302340103543347475237883909786287154142472752998454180269,217629966953473944232966575,51628402230521706544813665923744095684731976289546103344642485,25962742190879372964783418978613686,13203641914912256552917618882580156597536045495,28383014287977294411014581260598761658080946693512762770435659666034932152,3464723423825353321657053376543387266521279380826446541468419134306745,3763492480381408793662777604539,769326433668520695542942721621853095605872123052341692,769323143817802384360383300226716725324019621778176445,51628868207941717978658953044751469083257627737847349485287870,769323143817802384360383300226715100767541038160820671,10304702149267915789861260262619585,249915310332793356762895686434809461189,51628402230521340990916690547805835197103771993071987284982215,422944893563027667249755307667115267592938085600684483063128734153,15578455482946544734301050450688462,769326433668477125442677197948340975986269723630549459,422944692695736215184542454645694544175834949949786538424612633054,422944692695736215184542492763965860746433010757444034813827693050,769331914299404757529998644668835809355178995813923327]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3611963206289957508845415866292411852471704697341793958978805122556817621593274143556157604308167947075910222970030888388725099539126501170938882407676761547320630735465910658158848180794834500156210188956947921244044447481742201099116033439431265622405299170462939359913274491663026460715623726180889800360976148073341551955167108504463944545305030903157789287081697037503910024831604446333975479300969775242143305184111610180695873567605080818684309401252292722961252357612746554899238943397651559692678034694682113847778623384816511835156647521359807328242651142910867633653647365986464364751256265422598490517736843762961843668692979071185878306735003295837187771723830792324058032382819021490122663392685898369385243672073812592285528461698913820900091653696062210425102495914837172280981302737184635704786991033234875411561213426954972499009255136356836296427102543322421820836000341018601456027276608495140150463141198266033989224830693574415072489880884063410169871830234787873430652920309330756458326430273302530981557741959718527893680061462638569723565730334767231934415738112124366347042651280605830971385554524344109790555388916790622448535209957636956145050224393660141292109936019245035173177445585106508387879783933458119664050026742843698883353667386035360696046029237159468004437026707435581902241766110404344261390661744846647929823339042073306266553704847677160888117323624859468267265161197586150127981323099378397408909733050430986435567507741372080845611627294587739255453602295942343758224447809042042330792290209748302570981969420922717396075202585333855379313875794206839135241452346933357246423269326758849994696235991819287630301678110625461986558848597996832089799228498538838890488026151721295935299541169967047038091898351371681144021128293173268372946604387217884609753983581585046901714329792384489358866866579446612556528227150440528703133336843169380530060863107905216323505913693527537858515929338057102860910296997121225360486585203090904109208022195763551300239152101427894762653363154073464507513111251505431866399057062801830523141227183513683188833607748541638382807117987337753542498298361533083265301511250157096879286782120069796812931557711257918282471157108661243123353924535518015185958865630294187374029250998318886603631292676177189875907896963340530864796124866080089608293298988452218495703754191961873322037358115449700989875266661042108073957335403397222097116409935097952731210899334774914939589136337889995565531540548122931136053226522728047685460166409752569469196594778840049723838438086475635800122151578219790338335949307337477188436073529931310095465621275607415231091469534520827568264376659820481702512188793688417324493246568420134834430373065052164870329682142484645029314981194212978628194045444851154763217705873091004877049379511915400707066017993799042607730702178763183591451954058760437764540959351714337205317344828917291606222780355464712516880883801850745903165451802545205224952740525109080461359707638685324659223171704866618738736413258071726293888632758471643713704275888789384484287048240416537858006559808697212012444676623942495785778098879132451016881882256233776688619502107829343342899462716946104466618272440398517003082)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [51628402323321214731822247210419502253633781024694308756044344,93911695164955581496014340842269285821625847298654,6302307178834461684656942698313917657672876580642210757303,46051916349210466943086348166488857206021050983817561014126732331807849276,51628868240881043709690846291061667535095277049263437364116293,6302352076164760489994590158831564467508877839166543805256,3464723423825353321657053376527045737216947539159296924271480581438283,422939871072430825397589523501836637843865666401281354022499171148,422939871268605222963665006504746317916341289617347713376072285007,5284768308103480403747926216385179056661514672923876285574026573429585,769323143817802384360383310136281816279087556521311058,6302322144612521537887786775526220559204061188515471604563,769323144754460907947696192345162394675612324067588948,2525699944805182400079638379349,6302337113678067969075988747253938330628918751955671890774,310731423965091309408533335,232139881090491989483895640,769328260545409450872644890356750113860197253442222937,232515972667503795104027096805944896820760608682031136581609060277027731716954,6302385005990373887642707596884563321742593364275685014363,6302385000873646286022708021707534030592155324974403730268,308308849310788272138173277,2060125676673878196547737533278,249915310332672464180934190516688698207,5709649626613194293898301844227126892295928672,93912587194763522720940002271000191756086086515556,36750094003724708789093,680645826161777091258467349897190781008743,180784175798904427588505267738562018154,2466248593722326672720104012651,769324241415906790889619800499594670744382203321695084,22717140643576434645281518821981038,3464762923367749269535179357249391214869165628280939733154321344543599,6302295204386171628683784858278601383320282841652630174576,51628672048512487144885082510987720266770304000393203485555571,422939871072430825397946406232327987365686436773394414080332446580,1904751845761925085716737635828484543974099502537899734618304172834341949495196534,769333010425730776307129022609804764202427081305308023,6302370042040484665861783066892361325606807397699098557309,35340406066717772849346771997421668295250723358034243667479889102173649791,422944090093993565133204516482851459597745921568541572802140224395,6302382016488774727280123472572304120923760550387748486030,3464771154907880986211769516229120564055043863068012320186991430122495]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 236948626437933878206710048961393637580422309099097934554278000214761785072426038495006357778419069983363019089710293894324671416384579545601420300411252050422602906104393500407641109977283009842346708718411830802624227737362282994006725246983707853898190152702545244586798975482221883830989833395417049398949098168420276080248719603239070394014747481872128069712463057190242247650481996731080927717541094428752187670315809767444464361595576895394585016135762764491569707174326100505120258939526740928790580873344382405616043536151473589099761195780402623314835801696621552312224997991096611887668238414614224337764960002420809691687848505734483276707612840401172857970266563459241311891541871229117727039664106198851681015315747229728699778038165311186253540339271201651642788019528595051461000534535335293307132385059875007556249238258006195918140738891648364985107936603453383113099622256666405331417658845900202223920315570074124130593566317970474717435101188398691518497834615556681309772677973765139653978626017431122024769785756351425288212007637097035292852494181702349192400018452238708530016200735273039406810631094299005703725380140897256337581855688453600988048788207760560818102652085969164962881531018301141134274753964841391625835970994430705901129531142072189014758844158976419487640285696978704096050558919754470782230039736676703406163537857239676924736075257884134006383704208872623912886574553446234548635833167124540829005352772497521219704048766725538962169731653495873293332195565120766895840771144737063346626498814129567624302236854152102279102021070897734813225736341035103171663827967432547486032163259701798290184176437741048494350100598798325865778352046558087726627587713995463508812759283719289141374996374760069575056880636986718886752358265625963762879793549831890614451401988556502472102011221752934834789708922318058914422440816675829356992684564761712701681358776213665516536739701181806322772482837439803385777761260660045529254533581774753707600771994603123878829711073616226186068713799120971341725637707790759301390506842091454947922918988914091533950893098122059263552202990808504554442080274472606991996124648687471137911785863381517458388317692326896888913261401897953403563172194425536131511106232098304078461292284386333304148379496307024017922755405277604571019989332447269706551477908036787077105870126186484433258325138347098507100694214893731744819201668443246669049351037661276995779225679146531851806015673280345382991056395895044230684333838873895763661306572663226716589409340132432877392246633141574457687800073054242705584080516896646967159793670617359870945714821033260739908361804317200408641731328114300360468566657095729567205118231551626456112560839793784542738775388652462105852884312776036030960133746530621261283722763935679884800499370075874954292155493745591860695968833437853426428024836967947158107608624792139722693652035510971451482559500890506403691685864)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [93912810202215508027171401910523391324681640655931,696978715322273238488199846281568968817726,25962752021863400093072133259574668,304685908990675565065715085,11463971533655505992238486936274377720030608843,769331914299502778129940369846180226990162339355901388,51628623008655179436441615043395974577885985092512185736019406,51628524940925244248466672917852666922931477148485690171112911,51628623008664679375490227501258399997062426827787026428116432,11463808176186716323500622811843201957010652625,769323143817802384360383300179559910595126367582404050,769331548924093445404210818923758252285609859853106643,51628966287656333350922608874483079298961860129015800840633812,51628402314331517937554287121020808406542589633343628579749334,6302307178835710553613308628524682638712149778779268759002,1586141054309416517930639720470673173628696416604665561076780084370777702282931176036362729544326943592097313178184525687251287293439]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1583767672939928249010508580173528926244021985082303905295363665198914670344417899637122002134928875384728882689987238818620596492313823722205419667942684834839999047144581143029224354458217948519493936527543817354002615588937431394671820615960740759567519679466237028020679146793437673692831362111800017959719006693331853926783007344397908623752137128711132786568303857795747291962027268951629388200406068158049851783274061689440636384769301260687723105856896496105808499160504134511372898840477402273361785611770831623273161559914993141007510789272230793235529095247149063788408586946942538134274921755543225850310820645087500380437472355985208616592450709682294322435170183513547630835395055445217171153498535505130178257508583837012946583359953681743007608689699249864230914129009980331628140692261199972746641879787828884652657563143014961106152269571809696938166067832272143993574120806155396189722309249501229311841810507119279132489171954175429994574431279582223216540650701492329813327044124942293992764102045946409987217997975219491268707142933630919612575339096555327170001889202851874462570358116335570565587460715746557659502290064342107843397690790322351177052777154967276735548184270773179349756282567902523221695539794477950095044000949498714337454537153544743943885599740637507411011417288060691876471861698208920873543098903359627119607697257094639114848665769260332554741672736018643163081454617159236884744203226816078186299861828966523025006916796468303992060659750178229057061200191731701575190144401790170980484738150795535440970069245909713432503881931633615639803923224012283327327615605455926143785824420014374794768586643787257009708759225577294981111976548533227559715825147690445924407572346664680073288639017291007538187079133954236912107600895439650213562478976491593823981594622219832865995860586973253565682820358111850106422450651533309167607938183570841499382027629901043144491816666797667166253868305543163386976321127807246497081374877956899157130462034918944904942878045989612985725478543724123780317340816772585301974476415172625389699380304266196243708773867603821766766065283767986927133063321031687158799987812018758161304988647587765210087206717038530632542352184105306973165486377788474319150077126144557927998259057552301513898392334508313530374937522424398390485914418341022752588164656552349747250539506214002127899421618264419693906693926569993442814585549767739579485241840054320439231913753386130833130110313961124837029245636160779790023578387694316115002024303738582175002746995393140849967879438557101851875278549435827063866164839785437647422578423107100430326373173627457555660357984519648147270626827815930172992586757468836878041615724645849367175742420967653814820066491424135288403628406295830755872886791608422590535177956503075491906597145517882484634989347772380301540529660243036174816340310858888622688704)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [28383162630220770682679004004351745372465373500276353112369841839688433219,422944692695736215184587137810506212391426918726348296303232204537,93911516579321580122117102072700184376828904128455,769331914299502778129940369844966578984360559041101769,422944692793914705753806073882317306358030138841680715482915979210,422939871072430825398169402787963633737790331994891399292238741476,9220262496993005174268176098636454123935807152310667493349,103906291902228777691544547076216845801901419481705018038256092933787216610860873022975562240240795629,153711673678695083472725530476167304760088956654494392529666973081024374849899470975972912811304657972721432733430594424947852378101967372287]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 191984991653072419029208760279616932659021927765781336269724945562347852914638404703752133116198324670475638486162806734916165064102746304212356987412091649771955285903311833293328439507513498350496057514699847868882527125541247927107443040965560399510216380538080473538220200633258417872183554316874116660057026746948018140797797793787950568351891508039200119595881143012995610178398267635258028964332170050963161398041740839060722380086313811497261853527952503604144815425327429015032369008226432775215521057349758063431579257521824355298406498767669534638067816930699939538071578043899908279431120850407763524345314817712897417415323066214022981123573562607724755007002070160612942821492273107330811070662507193814091226087141191732956313957531515539501486592426207598993693893474962710121877930665400598260308179878582524729575345299404281504865274607233125993862610213121082090479647542984482499006840900735017383548565163025714109710512890310743045571255780952254395148347510557471555829270759353189729176696655173439127433394408995676085389629668127202758917830763498872557233265257533385830596196343201673545654279005842529763236510199595336225140002671667076067888321884796643751644630972906334736113319058162327912917122944576400188530494777533775761184190056682400842299302701556127242450982509650479467004680345635848576577401674658500939781141277198996846421930746091337055650124754078898747752044229589531891266858235379629579606068968542183291960768824060574254996818291187463602738577920756388873695116855700724172528398286422174365810575969182116541221198876398835401495480830886216287205317768945601459517592335196236625062663536323000325456912574426382391797673937330292730363520654839874636890149466931381879765465963720297954608769668814043319311785760189122762715422553730846152390242208220298133114222242808393973822498942448873361918150495653366278559045197216746103390274519311620692733073544713801962137903009648233463703138099030105042182436043081306993406028195056804102549653026041778235892319509021135983041079360792469396029007690663575090725109996740156217641940712654106778286237294406488110008330247507114048186677557039022356680547882346255581742791915585467755431549872081151007016904378942100692666796338504639917716256215193002187512177818711776993446512431542794333798837690944071745908879788989261181524752970072706160074881142150842941423677001832318584066174703782698640613845708092569156930078750088861042540866155305007778112807737476703904759375472468141519302984621485477352328682590122007433092942888071925378721698595670444601633548513268088203722112126363319068115029503200166662121189517655423219577055847336186211904876079181893934315304802679049281591387677191048723462204800322186081704218730540585663389740)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28383014287977294411053496300658672333455183466317541544698986956392808513,3464762926782958602989494426308709562081523578033077820207232953139266,769323143817802384360383300188029474900185067774328902,93911516579321580122176536499264557559915880955975,6302295194155437132680259995457287592371121328762018381896,6302367041941526758440471509819522500760920361768909324373,6302295194155437132688236255907546921260032967230629134425,769323144754460909941862853136252899993484427489755229,422940675350661487400282004569445328191668334126987329387128733791,769323143817802384360383300196491955619462078371512417,769323143817802384360383300196491956196019587698180194,470665931796095449397312102901281865973883318254057352771247226981,769323143817802384360383300179557253921699578214072422,769323143817802384360383300196491956196010791605157992,76737593908560941094261370169285733852988282888434196461961323,628634369298931229444189144426788731723690897297393288130560573549,4314014406615174797972120003446644738261344847390822796602493264248942,51628402230521340990916689880757551981170590923322313617490032,422939871072430825397589523503831615810960142716942581432090673265,628634369298931229444189144426788731723690896559055183806280810610,447628867993598564807142534345478958735748245830900897094060949619,4071374886610819039820116867663458092745223517987858259265536456704116,93911516579321580122117102072700184398819136684149,3666975686603559442900111641358163629638731079815533891176410003030134,6302295204386171628683784858278601382434839126114571698295,6302328130921934460481178228529618359607683655880026669179,93911516579321580122117102073881640715063049633983,93911516579321580122245861141464718999295326732525,93911516579321580122245861141463998317801831186670,769333010425730776307129022608591706312186121485074672,93911516726326886026619100346379381113530805961126,70273306902610903252870590661321928386016843323959499934635915171556542728543974524114207764668269055]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 141917181473683752397132439659481706451368800536188829635577127105785220044548144752121699831953353321743110870496008095766108139282926764676475571126921093601528941653390574370300839652121892045183946333681956311028348845696829288589635682343985532373308193932418245831053115368459759691068886618047206722369283793627811847385402250656762382384953397008596966212784701985394280468025849786516746696981005908320587180381670129395910594308563835397589699235798217409582570191232794312389372030380511095710989853883501249100487108577456471699618237148325258567711674744875688339107898763921327279259204303112768790627521840061468736392273510900631701750207588249261894237101443110864268360197781347398439349924670185008777495048765502254435956274869292423505033894238791056432957632047165890920869117437036519141526976483690422973194670693091156721359818107076452688593980375978088484121035974923039842073842729479634058188988982243742440609931728946106318928764531416468104941101351128864886669674135582676260576514558920960369249151288787235727607107968179148907120634957084733902339586504731481686596589253435533976357245643697104744955473164632268229790729524017641433288637227402768889791814130544605125708459674905392119796951668207265121752935172822031873067486408965679542958239150411427464196973011797417114250797124917476082656708272734581200081511706366018989373055477987178620804390538052785135603756192689675793404130848309112284735737844804105035991169881568621551171293577699688911298111152874055516228791379878835141149247124489765694158768387996684740056119613871572311370475035588712235416045563793546611222745958593485078031380789001334824150134884320667924786979530017905612092596878516125540293794486746547178920608465929171359331043336097566113185322126203369505964648446852760702393960854298275491878605527740300817120038703731299729943625394811010046075232769948246246804286328754809328236034566699916429328557672429072830034884205707774544985805675423463222812927568567272779908943910342191117882324364331311834389309493450892717928085621436947161700987975589739955617534104016063260234526544759626952021544411030882145786851280059238481562025587415917162166342729732922762802891026223885873821070398245871325702267112984573120124822139288873109428422353975901973756402636103355043957313568672965720148686501027987006194082582225628051091587029194228831687117104295606777817389216120974991508274436999740552978718124606588440017350637246790713986592403646844514368535443718408747650694769718575581283718442929202696880616765594521939603996920428527539663762665262580697543399689023866714289889736806857783583996744584094046835250156384603354172679285202230692217067775902992919045406887419218239633210049163894110923238285599124343111408706232721496328378545088441288354734602095506867689753926998688217692170921087165826676513480693373883366032968680451996530882865555278766127925017568429939885933)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [11463808176186716323500622811608909223271121742,496994004713234746071791609822199474212063417575499228730729481041,11463808176186716323500622811807173159991690078,422944692695736215184587137817153407164598075539037737131563074407,6302307178834461690104119430688694976832996666894315733875,278657404862713924797824061865810169242421968225954254962834325505382778979195,769331914478088412131314267068016717112880965172380554,769324606791316124280288016441491086039096183986897809,6302325139229554720531920678434688780352741134277128012725,8578337501423660335443659238242320429898325161514235309904935147622423991736366448264767297864691,1904769038067855139787104810235057438103658258755849363996942433072672959020450808,513514815407057876225737345846334908712414232972149309614578492107594658671174509098913339987554717709653100141495295]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 932476289334666816514232406550837158217508506677619673073914708649981480572146214497603888249448580669924075833101445412510493885006231988607739495447545247370301384731662232074963255446847377930221995606527582651942049896177146323499798415820214327486062102841275116424277636973982791244806166152124834981506655007109318162826425003966405233444229235532899943936671906274102920247249628685197833694522726563737671082136087852806362628746833682477847730288712489946344208482031910866706222737546307197696089288114242366877613316469154087466379707001110188305625393552043670396046140118974252934771153289002294330910100245395667698515736648888767711731066546092679443241964986995564864199867849934247350592396473232973950691723439224596990984317902601741851017632515601292078962013482520720901499643159999149344219972688639520288220230603376269434716072380030151461700345366255073408729859836772339178067242929629283864351141722537252161317936777151530856384904694841023904274381271307648389617539380172774422223191705379467355656256792739726286734134109604587709072902658230895674421805747010161811687254509380503757788716662766628041960917940115006009555222965671331603869715265652002435599545977744528959024683282004014761072134829978910683984103917432508171591115789600855561275103496971152723930325416495631367976489663527481562334937660688593956084321696943193430134670276013920920939022825550731790552429620958564275694569525648195538277246262898107227393478659737490761517531663540411271843071300222074099980537467637886853404994165274972303537679381014397958525390553738745820021822552257874008104833645324129418516806045382085408435243419047514223652481859726084616341399181507599926094641243313096181024148838833839237764053149373754923848469216559050598354668779667357110623143941753254382195090520777917757803429202616391248942223132638079472185340068084779066224512253181815995545836215900066553464049176393922434609386834471038074354088081120061817015348504517741822284002636358751135526741175046145706652253822563154695351583148158437624917102353380811115532768705564007004733942651268441008454798774085614092749815288399232745822263357916831562931684022565038217817605068501774197154444371056382558482760083327169116324390056269873816746546429945217248888066933984767247691520277067021835424651418105278303341201087488367179720759360844475131373216528223371451909122087775634244267892885420962258268483989794243138646043681341028399216829286216620292858653520801718095746827392478501959026213602295296522237560883026023209713742207585812786477459400280859140780869826083989987572714886318243742425947204549216781838434714281366395622966865716519438979784531953461057013823404838460372807705535166348961417649547345998778812961630149122045200231504071954990427654161687562923198928)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1399390646507167519958572120557722539443440]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 241 s26 17408 (Replay.Compact.unpack 241 17408 1459923504803120319436256619069387913663991141845982606437462212932699118190960015978467102670939259942383843927368255947368990491133490389722723155733203243871808229454281645610664754472412922496976447505433075191794451792901245899577272367038744407663534729005807957987356688696411432837297713537852554265726848010956547042589559553859465890274007083910935008294197417291644971608052491136077803833741688941139219804571913864190621986902503511159959487220807418807434115084830956051595108125697648002753591493900082506164872504920522095419221884821122953151957724351970542597456736256660958237857413011271299648499287794799654388855578928445290446363848311426314242095800249544868432917506794304227947996639647258809676528200746153564030658091050016727707211040758029494328536619264729147198375288364592291540725134265619902218468805710211167955890853566058379429917524190361793964853877352862504757808000275831042942358714859493028493371737984111143724006210353460597565782028814648292161389035435816156265968222188614109229224409474630228003983277578067715073947218178646205413872374814747739438359046727393521518100593326900650127954104402532396473886160600692860515313494718288295276699012548010085950507649520904131696846952973371984602340403830414991023969143788)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187928771109981394390529275606968020238184062433274074497024 := by
  have h := step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))) 17648
  rw [show get s27 17648 = 231584178528552284187928771109981394390529275606968020238184062433274074497024 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have bit8 : assign z 93 = true := by
    have eq : assign z 93 = true ↔ Seen z 28 1 := cell (x:=28) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187928771109981394390529275606968020238184062433274074497024 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187928771109981394390529275606968020238184062433274074497024 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187928771109981394390529275606968020238184062433274074497024 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187928771109981394390529275606968020238184062433274074497024 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
