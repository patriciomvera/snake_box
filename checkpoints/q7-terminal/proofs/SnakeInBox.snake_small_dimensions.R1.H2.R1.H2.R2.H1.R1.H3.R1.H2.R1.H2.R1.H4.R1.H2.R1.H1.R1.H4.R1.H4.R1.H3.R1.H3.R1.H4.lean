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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275125763) (leaf 2348867587)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 10939834499))))) (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))) (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 81923079708803) (leaf 90719172731011)))))) (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 39033266823171) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 7379454313395251101828) (.fork (leaf 7379454317793297612932) (leaf 1138699)))) (.fork (.fork (leaf 41232558546947) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 81000834017453136196747268)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 25840603766799))) (.fork (leaf 96217938927759) (.fork (leaf 7600770206283894702214) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 7674566190327676371080)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252833928) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 7748434236364146507923))) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131)))))) (.fork (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 99516339626131))) (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269))) (.fork (leaf 7822230218758660702340) (.fork (leaf 1237015) (leaf 17044108140563)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30238247673875) (leaf 47832447000599)) (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559)))) (.fork (.fork (leaf 7895918115861830975622) (.fork (leaf 1253401) (leaf 84628054252196339615170568))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))))) (.fork (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339))) (.fork (leaf 120407194820755) (.fork (leaf 120409073901723) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 88521223397517) (leaf 86322065875085)) (.fork (leaf 6936696433977169445004) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724)))) (.fork (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559))) (.fork (leaf 34636831121431) (.fork (leaf 52229017165847) (leaf 7010483411371519295630))))) (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 18144022437905)) (.fork (leaf 87046201075363972919820304) (.fork (leaf 88521357631641) (leaf 106113677910173)))) (.fork (.fork (leaf 123705863954589) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 123705863938201)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 98417767637123))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627))))) (.fork (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 125906229436579)))) (.fork (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (leaf 125906229436549) (.fork (leaf 6641602578041397330052) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239321546787) (leaf 88859811120685952352403462)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (.fork (leaf 26940786647049) (leaf 89464347826474012186542088))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 1400875))))) (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (leaf 129205167055019) (.fork (leaf 129205167022243) (leaf 8633859947400709554314))) (.fork (leaf 95119232770189) (.fork (leaf 6936768500368374268044) (leaf 8707709976289488486564)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)) (.fork (leaf 8707709976289488437388) (.fork (leaf 91277957943850287122169870) (leaf 97318524510375)))) (.fork (.fork (leaf 131404458762415) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651726))) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 62125695688745))))) (.fork (.fork (.fork (leaf 62125695688721) (leaf 62125695639569)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 1466419))) (.fork (leaf 63225610018867) (.fork (leaf 63225475784739) (leaf 63225475784723)))))) (.fork (.fork (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667)))) (.fork (.fork (leaf 133602945163427) (.fork (leaf 133602945163411) (leaf 133603213598883))) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 33538661834789))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 9002857884217955877012)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9002857885867424645268) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076653869361651826838)))) (.fork (.fork (leaf 9076653868811560468630) (.fork (leaf 1515577) (leaf 31339638497305))) (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 66524279021593))))) (.fork (.fork (.fork (leaf 106115288719541) (leaf 101717107974297)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 1531963) (.fork (leaf 105015911211163) (leaf 102816351084699))) (.fork (leaf 138001260044443) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 1548349) (leaf 68723570810909)))) (.fork (.fork (leaf 95507501207548606221221916) (.fork (leaf 106115557187765) (leaf 106115557187757))) (.fork (leaf 106115557187741) (.fork (leaf 139101174472891) (leaf 103916399665325))))) (.fork (.fork (.fork (leaf 103916399665309) (leaf 139100906021045)) (.fork (leaf 103916399599773) (.fork (leaf 139100906021021) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 106115557073053) (leaf 103915996946589))) (.fork (leaf 139100905971869) (.fork (leaf 1564735) (leaf 69823216607263)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115691405495) (leaf 106115691405487)) (.fork (leaf 106115691405471) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 105015911309487))) (.fork (leaf 105015911309471) (.fork (leaf 105015911243935) (leaf 1581121))))) (.fork (.fork (.fork (leaf 141300197744801) (leaf 141300197695665)) (.fork (leaf 7121298999747529801888) (.fork (leaf 1613893) (leaf 97926681079912863791333380)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 125908377247941) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 7822338331541218279556) (leaf 70)))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 5839052807) (leaf 6912794631)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 13490512007) (leaf 15503843527))) (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 44535120453701)) (.fork (leaf 128106595147973) (.fork (leaf 119310502125705) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 817072465783336024931681452042) (leaf 13893214411))) (.fork (leaf 14698520779) (.fork (leaf 15772262603) (leaf 13758980235)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772278987) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 59928820162635) (.fork (leaf 59929625469003) (leaf 130306155323595))) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))))) (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655)))) (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 122609439695047))) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (.fork (leaf 63227623530515) (leaf 133605092925651))) (.fork (leaf 133605361361107) (.fork (leaf 133605361344659) (leaf 8043744303020015894674))))) (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119311441649815) (leaf 122609976533143)) (.fork (leaf 1777753) (.fork (leaf 66526426882073) (leaf 66526963769429)))) (.fork (.fork (leaf 66526426865689) (leaf 123709622509781)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 52233044189259)) (.fork (leaf 121510733373595) (.fork (leaf 9224371956933029675162) (leaf 1810525)))) (.fork (.fork (leaf 68725718605909) (.fork (leaf 68725987057749) (leaf 68725718556749))) (.fork (leaf 68725718556701) (.fork (leaf 123709890977949) (leaf 121510733455517)))))) (.fork (.fork (.fork (.fork (leaf 123709890928797) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 123710025195679)))) (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 8302034753247350751392) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 1876069))))) (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003074083391570215076))) (.fork (leaf 9003074085041038983332) (.fork (leaf 61029808136231) (leaf 128108608643271)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 131407277777095) (leaf 135805324288199)) (.fork (leaf 128108608413863) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (leaf 1908841) (.fork (leaf 66527500754985) (leaf 66528037642341))) (.fork (leaf 62129454227497) (.fork (leaf 66527500738601) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 66527500509225) (leaf 9150666052579047833768)) (.fork (leaf 1925227) (.fork (leaf 61030076801099) (leaf 131407546245323)))) (.fork (.fork (leaf 138004616011979) (.fork (leaf 130307900137643) (leaf 138004481532075))) (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 68727060930637)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307900350637) (leaf 132507057627309)))) (.fork (.fork (leaf 130307497500845) (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084))) (.fork (leaf 9298240007368015970476) (.fork (leaf 9298240007367613317292) (leaf 62129856929895))))) (.fork (.fork (.fork (leaf 69826572574827) (leaf 62129856929839)) (.fork (leaf 69826572574767) (.fork (leaf 9372026984762366017742) (leaf 1974385)))) (.fork (.fork (leaf 62129856946225) (.fork (leaf 70926084202545) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 7852679267) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (leaf 7718330419)) (.fork (leaf 7718199347) (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)))) (.fork (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))) (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291)))))) (.fork (.fork (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))) (.fork (.fork (leaf 16309313747) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701))))) (.fork (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733)))) (.fork (.fork (leaf 64329148571701) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 2023543)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377431)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421687) (leaf 135805995376823)))) (.fork (.fork (leaf 135805995245751) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 2056315)) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 69827243696235)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 139105067229371) (leaf 140204578857147))) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023841401)) (.fork (leaf 70927023841393) (.fork (leaf 70927023808625) (leaf 70926889590897)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 3162371)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3219847) (.fork (leaf 3227907) (leaf 3252619)))) (.fork (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479))) (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))))) (.fork (.fork (.fork (leaf 3547567) (leaf 3383707)) (.fork (leaf 3244301) (.fork (leaf 3457297) (leaf 3490073)))) (.fork (.fork (leaf 3522841) (.fork (leaf 3178785) (leaf 3244321))) (.fork (leaf 3162407) (.fork (leaf 3211559) (leaf 3408169)))))) (.fork (.fork (.fork (.fork (leaf 3457321) (leaf 3359023)) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3522869)))) (.fork (.fork (leaf 3178813) (.fork (leaf 3326269) (leaf 3350935))) (.fork (leaf 3547567) (.fork (leaf 3178821) (leaf 3195205))))) (.fork (.fork (.fork (leaf 3227973) (leaf 3342661)) (.fork (leaf 3211591) (.fork (leaf 3162443) (leaf 3244363)))) (.fork (.fork (leaf 3293515) (.fork (leaf 3342667) (leaf 3244369))) (.fork (leaf 3342673) (.fork (leaf 3391829) (leaf 3539285)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3318163) (leaf 3391845)) (.fork (leaf 3424613) (.fork (leaf 3457381) (leaf 3539301)))) (.fork (.fork (leaf 3309933) (.fork (leaf 3375473) (leaf 3408241))) (.fork (leaf 3441009) (.fork (leaf 3457393) (leaf 3482023))))) (.fork (.fork (.fork (leaf 3359091) (leaf 3252619)) (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3473785) (leaf 3506553))) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (leaf 3383707) (.fork (leaf 3441023) (leaf 67))) (.fork (leaf 195) (.fork (leaf 1105931) (leaf 9663807495))))) (.fork (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10603446279) (.fork (leaf 10604306462) (leaf 11543085063)))) (.fork (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (leaf 12080021511) (.fork (leaf 12080701492) (leaf 1695879)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 14227767303) (leaf 15301640199)) (.fork (leaf 15301927012) (.fork (leaf 16643981319) (leaf 16644104312)))) (.fork (.fork (leaf 16912449543) (.fork (leaf 16912539772) (leaf 17046683655))) (.fork (leaf 17046757502) (.fork (leaf 10201686040) (leaf 10603446283))))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 1695883))) (.fork (leaf 15301640203) (.fork (leaf 15301959780) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 16912449547)) (.fork (leaf 16912572540) (.fork (leaf 17046683659) (leaf 17046790270)))) (.fork (.fork (leaf 94567664025616) (.fork (leaf 95667175669776) (leaf 136349106503696))) (.fork (leaf 138548129792016) (.fork (leaf 139647641436176) (leaf 86871619387416))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 139648178307096) (.fork (leaf 94568603549726) (leaf 95668115193886))) (.fork (leaf 98966650126366) (.fork (leaf 10603847710) (leaf 13892829214)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 116558836432926) (leaf 125354929586206)) (.fork (leaf 136350046027806) (.fork (leaf 138549069316126) (leaf 139648580960286)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543371820))) (.fork (leaf 13892943916) (.fork (leaf 116559775957036) (leaf 125355869110316))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 139649520484396) (.fork (leaf 98967723868206) (leaf 11677589550)))) (.fork (.fork (leaf 13892960302) (.fork (leaf 116559910174766) (leaf 125356003328046))) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 139649654702126)))))) (.fork (.fork (.fork (.fork (leaf 12080242740) (leaf 13893009460)) (.fork (leaf 125356405981236) (.fork (leaf 136351522422836) (leaf 138550545711156)))) (.fork (.fork (leaf 139650057355316) (.fork (leaf 14227767375) (leaf 15301640271))) (.fork (leaf 16643981391) (.fork (leaf 16644694136) (leaf 16912449615))))) (.fork (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 138552693194836) (leaf 139652204838996)))) (.fork (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 139653278580836))) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩,⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 37] (by decide)),⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 41] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 41] (by decide)),⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 8, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩,⟨(m.upC 12 1 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 15, 5] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩,⟨(m.upC 14 0 [15, 10, 30] (by decide)),⟨(m.upC 14 0 [15, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [20, 24, 0] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.upC 19 0 [17, 23, 3] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 28, 52] (by decide)),⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 17, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 30, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),⟨(m.upC 23 1 [21, 31, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨(m.upC 24 0 [25, 26, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 29, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),⟨(m.upC 27 1 [26, 31, 59] (by decide)),(m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩,⟨⟨(m.sepC 28 (by decide)),⟨(m.upC 28 1 [30, 20, 12] (by decide)),(m.upC 28 1 [24, 20, 12] (by decide))⟩⟩,⟨(m.upC 28 1 [20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.lowC 29 0 [28, 31, 25, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 31, 25] (by decide)),(m.upC 29 1 [28, 31, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [28, 31, 13] (by decide)),⟨(m.upC 29 1 [28, 31, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 21, 13] (by decide)),(m.upC 29 1 [25, 21, 13] (by decide))⟩⟩,⟨(m.upC 29 1 [25, 13, 61] (by decide)),⟨(m.sepC 30 (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 14] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),⟨(m.upC 30 1 [31, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [30, 15, 63] (by decide)),(m.upC 31 1 [27, 23, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),⟨(m.sepC 33 (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [41, 49, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 2] (by decide)),(m.upC 34 0 [50, 2] (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 50] (by decide))⟩⟩,⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 38] (by decide))⟩⟩,⟨(m.upC 36 1 [37, 44] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [38, 52] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 39 0 [35, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),⟨(m.upC 40 0 [41, 56, 8] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 59, 11] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 61, 13] (by decide)),⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 60, 36] (by decide)),⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.upC 54 0 [55, 52, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.sepC 55 (by decide))⟩⟩⟩,⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩,⟨(m.upC 56 0 [40, 24] (by decide)),⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.sepC 62 (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 55] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 31] (by decide)),⟨(m.upC 63 1 [62, 47, 31] (by decide)),(m.upC 63 1 [61, 47, 31] (by decide))⟩⟩,⟨(m.upC 63 1 [59, 47, 31] (by decide)),⟨(m.upC 63 1 [55, 47, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.conC 1 (by decide)),⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩,⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),⟨(m.bitC 7 3 (by decide)),(m.bitC 11 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 15 0 (by decide)),(m.bitC 15 2 (by decide))⟩⟩,⟨(m.bitC 18 0 (by decide)),⟨(m.bitC 18 1 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 29 0 (by decide)),⟨(m.bitC 29 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 33 0 (by decide)),(m.bitC 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 36 0 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨(m.bitC 39 5 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.conC 4 (by decide)),(m.bitC 49 1 (by decide))⟩,⟨(m.bitC 49 2 (by decide)),⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),⟨(m.bitC 55 0 (by decide)),(m.bitC 55 1 (by decide))⟩⟩,⟨(m.bitC 55 2 (by decide)),⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 56 0 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 2 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 14 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨(m.pairC 2 0 25 0 (by decide)),⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 1 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 61 0 (by decide)),⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩⟩,⟨(m.pairC 2 1 62 0 (by decide)),⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 25 0 (by decide)),⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩⟩,⟨(m.pairC 4 0 49 0 (by decide)),⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩,⟨(m.pairC 4 1 61 0 (by decide)),⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),⟨(m.pairC 7 0 22 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 7 0 62 0 (by decide)),(m.pairC 11 0 14 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 21 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩,⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 21 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨(m.pairC 14 0 25 0 (by decide)),⟨(m.pairC 14 0 38 0 (by decide)),(m.pairC 14 0 38 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 14 0 41 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),⟨(m.pairC 14 0 61 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 22 0 (by decide)),⟨(m.pairC 21 0 25 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩⟩,⟨(m.pairC 21 0 38 1 (by decide)),⟨(m.pairC 21 0 41 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 21 0 62 0 (by decide)),⟨(m.pairC 22 0 25 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 38 1 (by decide)),⟨(m.pairC 22 0 41 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 62 0 (by decide)),⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩⟩,⟨(m.pairC 38 0 59 0 (by decide)),⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 49 0 62 0 (by decide))⟩⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,327691245096973,362875617185806,327692318838799,362876690927632,433245435105297,362878838411282,332092513292309,340889143185431,367281180872728,376077273894937,376077810765850,393671070552091,27651248156,19596021789,23354118174,27649085471,53959954465,62015639587,57718050852,62013018149,178140481753127,477242006474793,398961164933269543421546539,58794086445,63089053742,55033827375,63089512497,63086891058,34536232497912903700532,239715280654389,239718501879862,521224621297719,486039175204920,521223547293753,450852653797434,521227842523195,486039173369916,521223545458749,21745864767,25503961153,29798928451,32174977212080062009418,477245765029963,490439904563276,208932176760909,486042931925070,244119231500367,543221297156178,512434432610387,525628572143700,543220758188117,244120307208278,525630184984663,552018464051288,521231599505497,552017925083226,31947657307,31410196572,33021464670,31947067487,31946543200,31945494625,33020809314,33020285027,33019236452,26576785509,22281818214,3664450022650534889795930886247,66311589992,67385331817,65772556396,67385397357,66311000174,66310475887,66309427312,67384742001,67384217714,67383169139,60941766772,56645750901,302267762492004626020765814,274910391472247,266113224183928,266113223659641,266113222611066,274909317206139,274909315633277,257312834621567,556418656276608,538822176313473,538822175264898,538817880297603,279308438048900,266113760596101,547623100190854,560817239724167,543220758712456,543216463745161,279309511921802,274910928015499,279308974526604,279308974002317,556420267085966,560818313597071,552017925607568,552013630640273,295012731564574974149791894,2505885644570463920013420826776,2476109802223759511185823535259,3367337155829698736959615799452,251482546378130106297258142,311907879299243541086212257,23909610725211147210914,2416152740,6174249125,10469216422,36780085416,38390698154,40538181804,44833149102,3490025648,37853958322,38390829236,41612054710,45907022008,120960507809977,116561923903674,116561923379387,402469848453308,411265941475517,398071264547006,398071264022719,411266478346432,402469311058113,402469310533826,411265404080323,411265403556036,391706724319651455163306181,31289353326164871090374,33945864629959086248136,191337842970825,200133935993034,186939257491659,472847183614156,481643276636365,481642737668302,508035851194575,516831944216784,503637265715409,104431063256,111947714777,110876397786,473913975381508598435877083,494455678061052546466844893,2367220645020199975997378334942,113021456608,2337464144601039569515252420834,24989077512599129068293972283920611,217632033331310301114667238,85080409585223917500413821525277937895,102823137513,30830500685095895032031022117589228,102286266605,113023684846,28042366043830084112624,272040926355635695628194037,28485177916386451001591,27747218134252147839226,28485177916384302305531,28485177916393698758910,470287788290532664729211136,470277161668759962972721409,67797605706495997883648211980384342277,302266286590364541470970119,24015571433298488652639064568369416,233350725533615477018628362,105505788171,111948763406,28883300220580992939598538756722959,111950074130,4129922732009881355041239863571,37339687195366940021017,2228539926482603772240298643738,284125610047548079492993308,3723878399419406515654096589085,1881880445346907620353327534366,33208120860027728302367,308304126367774272855413024,114094805281,3763492480381408740881655828771,2476152119350389026202514788645,101212262694,85080896432399607344424866670119424296,3793203039553154298817187156265,2357267558304590876233798455594,4120019211105230444888229417259,70456386216624323759461067773664432431,30506011840789780536712606355067184,372358007887384040822149426,30992789678531565876414272769593653,30992789678531565930457468298039606,479948568225676996370370872,110873776447,116242682177,3773381483992360453135567294788,1911609144309554032844085170502,1938453072505124126963317885607733932200265,30506011848043778176258150432543053,302259497341767518455140686,24502240263406274219370601326874959,3733752895034952956850416652624,30506011848043778176258149627236689,3783299521304960605267365433683,19797899912666431536179420566294869,114097164630,4209150892753042071183292895575,29856974740725743986936139279012185,253228318989209752806616308309103350113,227305210955793596409876842,101209379208,3733781919733707576651456385424,3723878398533908723922275439006,3723878398533908688737902825889,1911606725867618993227567108514,1911609144309554043844301951395,29856974740725743914825768682164645,3763492480676610742045980365222,2416716485631858351272060948906,2436495720376259463445486866859,11463808186156413109350196267010242717771141549,28883270503974387380156560709915055,3763492480381408725488492253617,2079965361398698948907810525618,22067737074572339454134351930069427,114094018996,302259497341767517918794165,2476107384224474260752938897846,302259202175810550217937336,461828554846790343225610681,1822468994867658184605565194682,37339633152170875228604,24015403004543193405155310282772925,3723878399419406482655862362558,295005647150053973879329215,116241764800,34831632655246777520579,111949287876,1246944813012393125806699218289617168830923,287123632921345234632269049637967237582,32470161148251430588880,2228553225847625515833628430802,454574999821002989960434132,304682956502802060767793622,696981374102783361978372380764608531010008,3763492480381354750475570647513,696981374021574484519590694426090201551330,2436495720376259463439580762595,19959772940113096557003625862894053,23909826915584906826215,33649779844097590301161,36601258895891119215083,23909718829193849737709,2476109802223759500190170059246,2505820363166608626787749040623,34684040540910610682353,257528946796050265823351286,2476113429001218344082526769655,23909772878986988360184,32321614270791040504314,18580598798834651636898844389872127]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 297601328361922034093883756433784645559769057832830299591159669785051510488989723135201998890775898158146793258542331229580812122501559695545783047702934521227731787771981408957737533986843633960108510824539285134871316706172821556849177502469691682218160289072100087421155147947935433665467959359976265741946615343388932446692781218213197790935467650533281276237094735601299757215360277219987487195593231693616991967563022762446539953761025155719928412345480384011990244390735156784029531226599173167687539918039719025365956975998409426704577997695763735149606639414115051393920874734791783377392483924402846579452015979338796935845108140758581316342875169864972282355854145369537737349851313665917086954906294491478491372049037087323526178532757164074443540589558925821315093958230402081141571866664578052080064909703017868051131609038611211262563610731046157622812964812315523907683439656813549312652378613811641945518395537359965531877314286840951913203274721229873923878486960531103614621105037318928460366304801471241486333552108299989093282438149063544301201656784222219289268416922238811991673715018759231234821453035342724231551389809223617024718017929534796101483700251481607342363959958533734963793564271629578987343800353095311400745039208950094140963875390050269213412911669537499487975920251077269887490794035008434659248981562354636715908215957550607235177375468544284219103720686084022963321102160061940407838530194133663603454067987913221304488034874846342323787870075067689172775244189909802150178063947097301334014112542205991661897641080730815827121036583158301128297645335992802639728402365028166612721863421603034610605071041140121284855637262763379094102932265282204604186684101278910402611381375490203510085183724162597151188953877299854424726428057214449397109854667187910953596492372144827426702303791752318148202458905593936968500992347258746461797137900401971237337228353693204944786490325965534757335724298081028809128993464594701300837882504388344576985087911430848862880162095084593014512227515120175681328292456243176636879050912676689618771169122091050037518115862851827861525805095096972580912964284660484714301016291378111113701190859485192435072461384106592762569474149395868340641974679213329300447271786595997320023011997809606652828068980976045101029493828547991502773651632796245035527747694626546031677006314948928555519833457455573328221437340074109125526104896102776623298721581040037586353508817699070942435666644769817348647152552950252029037080083994286674964298949594711377316723925419163496681806193400367658180429659240059997596131344482939722424384229401120240848597690027121663193872109633313140681052380437646648082212650299458593809771472516416334961451694898001188790348340421235680499672458099445504350386070794990400265262453433888757030000934460094055665506314416636420054217155963539442468300329646784240518617164426993020990663882732998576170281162687997919968557658194812243174495024267400809281465555387090129994392567917596624171451349592895478312139494077466206200567296295193057695797274842327793348184137444465704670824282372657904657512584044617255054418308962724297451546474585500654348739179307449470224909120424382629602626977755983591562551091278292890031656339177912326638666412512220709086249921075720037804279608206898520335423900383477441609197585722034078776024090431390073945079605682803001890126758886442592919696440825451792136931801125334219611977388702875264716942702257747822687292476984712922663511524056169136977683884942709733961743511979480305599361675575974029507710417117234469409762714985190953784246290387974263673158771266021875940331189597389448540487452123429393830859077199518385336851568699830666301104720825590051817493806868381216829228605428641689786903116094541765937628424837041300500859693976867275296015403207902692711596273668626482791323113161742903400833102651288722034298934253629051209290914125828060008683646480833443037234207370176484597158055618237373238185012792112570508270580087328380697899959414404272527738198556299724240129201949203142762466488661695546037988134089477331374387765295660982480939070187801301623919654179582900636221442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [37191554706249824997889,32026394321216353145347,37486702611429177889285,180778902114907485288471325432191783430,276872497779647279658537482,2416724951802412891149093474831,51629113407239584496757324754089644991360463196888549985391121,51629113452142761515822965920026108588883378034049351962366482,6302310171990796241920233716658781504911902345408648876563,391706724409732243803738644,33945143970446965805589,29517817271173190390295,31583672463447323906584,31436639013189729227290,302259202175839138057458203,324003336069812544786797084,355439244482743809409618461,305885389230775280165753374,406213243949297436000260639,257528946796054668970463776,253902021276796855387787809,297423793973223807016079907,4090301396164705704361229619752,113023029801,475112864947218479671546411,106579530284,6302322144612387684416599369170125064104933731701953434160,6302322144612387684416599369170125064104789616513877578289,6302322144612387684416599369170125064104537414934744830514,6302322144612387684416599369170125064990413476037030875699,6302322144612387684416599369170125064104176975231144268340,6302322144612387684416599369170125064104681530122820686389,6302322144612387684416599369170125064104717558919839650358,6302322144612387684416599369170128692505742082872937058871,51629064394321405718361280148066846706355186051427793305375292,6302322144612387684416599369170129901431561697502111765053,30255578934535570723390,34682797512225863111231,769323143862403874757931433286257684471662193008742978,769323143862403874757444556419356057270067172079866437,37339633152164432024135,454574852247070182097588809,1257898213499720155471990952523,51628402233514496344203053478057058573451699298295921134309969,6302310171990796241920233716658781506388056202471131091538,302264663006639271734514261,2416735833167861145145346495062,6302322144611763203657355924982520403347308300601251893848,37192960029468036305498,2179007819572222628763344966239,2416735833167915194939288752736,3464741532812840449345654972821044138461388063637667575328595357504099,6302295194520812542015645073524852117019149329938196501095,2476109802223759500195002421864,6302295194520812542021627492030955302070874776787806884458,264782796933714012697236077,2179001772729533281170834887278,277154422952952319775224271699651990131,26566049920812311679609,3535696995859217580199873483387,85080734133502651064185549435918652050,85080409565402373451361176314947867297,51629113434178713560658219467192069504202097466468843857941160,307092543226093552830649009,244588337076039802588686110220977738419,2436545287220307378776486646452,279289906678997778231399094,277153449228916991009307096971806905021,34535493832798366831294,36306615475246240862912,6302331127367138432468243609787271708653153590479382942402,32026574447605503365827,2337458098201018016701543387844,2268127411667122595333709861573,357857391305911442713318087,51628623008665410170910383349535359210934949923867565088871115,422939871759006789196102689420753312783639186821576205668644590284,3733781917667456045622029193933,696982703330828670540887690939094566998735,287759176754980183470412497,51628524928949699519896043558957392114211752549704061049672406,295011108088942715088802519,2228552016921805903403476980441,85080896432399607344587011642351162075,32911838036754411623135,2337507670653596706381431476961,20365995605281247586097345128960744,20122596786517113258000764537803509,769331183548727672809455802600387199056841496333685496,2179001774795568621825156584185,28042438110221288936190,168831103911521256955801531206855955199,227305653569578170133058304,31879811277092125315844,2476152119645536931389383807749,3464741532812840374510924867293316837225752901741943760310548403884808,285334978570979689565917962,85080734133492979066594167933251490579,422942282509459945217714266745385357478673928784437763787489317652,264782796933714014039347990,2357271185524969736273956115223,3464731657976906491805990742750930706575413268672387053427622493328154,261155133526676654000476955,259947093583189105867264797,276876482852898333780480798,30992789678531565876414268742538015,2357324384901914691888170341152,272038565550731833475994401,51628402233514496344235720585281468665944183260622565022143266,273244834714925284021343011,3050424501049698372587767829284,1238086335987229873867779773224,20040902584573217726409714872488749,6302310171990930008275811796598048301789586794615261139758,1911609144161998110052523807547,261155133526676654541411133,233349840089919731243094846,51629113452142761515795722062537683490449409514026287920091967,6302376030908819103905424426855731229873268586470069015361,6302322144612521428994105966169331408842001973792471978819,769332645050386781783856946346881571440837574998135621,3525804365175551058874964513608,3464741531004250428023171412452065803939720116773855657326419167712075,36602447773617727247181,24352620850743750103887,19797493857452180447155474391044946,28485195987994196284243,2337507670653596803153755771759,769323143862403874757688044369804643314939829389923185,51628402233514496344170382382742993127098230140324032724374387,10304682343441378528099473394307960,10304702164991035805212681543062399,297423794045288006176936832,30830500685096632955841576960922497,295005647204103770776638338,422939871709966930792089530315117590993307770863050983118801769348,85080896432399606901774991719746802568,272040779520321841877619594,3723878398533872664338930373516,67797524626382444011397843746247807886,264782501767774641478079376,2268154009510857614275298366354,422945697326363781533612458616032239752419129278976612530302260116,2416692306525116194132773704597,2416692306082340262380816700311,3723878398533602450560311923608,2436499348039234091454317663129,769326433668520682250257075952032966191778228354716571,233348511491954676949619613,4549776740750834836536948293493531763521229732,85080734133465167279417053318921098155,10883814573794600609773286360042929405946893234,2179001770811017847711100736435,45676966728517853613367834981589959133023294526389,45677323562220431382320058271890768614548440290251,6179599768087806393435717690741063988117892850064544273392,16949965741529861736102589717463310544621933556,1158593872798270160357678071620016831021910506133787725245912951251159140061889059378251763478821979565454810200910147748808962299499217359606783]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2481568085156742290030098543047246606775978699991135144338877519939538848045292509255647010788549878420060624563358114077262444448511211172765896824818518740217110309645225918847022265159801451329354886678289315909705067040557547383589311035499984240183163480720363502724408987064345662552175760135280879786256477434121794702809394642102311151232572798435249762348376499300669045409144027828309921127672848933712725102810017342268002147036606108834501854435029937098867168159820900907544630942198661389911029496737200634729263259879898699683212012943315482193615122983346716742898026402967780103861983811380505358430958753387573792345444464308328767176469632177497721643808310409179789713565421244076053801668687713811518718409584623528931242752252382677700180136623704394714851614581876114499252205529526374579682346085728948166876835002202540701412650763905112271215648260585048996511389694634126884932356349069968004288332791850158738255479629544050626577299273917021490431735644922803808263613886940945042484100139709211277089071763360268766623733195789436840951357282680899907400490154750705456286095452113737090034661169972500055570002768639943088932469981890608841151503158086855436954657401728706188074655685194450880441879000107735534498923999598956648887773280462484554971176727562738171393907136860575728194269405574604920269561109208549331598589753945231198249225324917392592909393774676072783073330481967545368677073784546196217534453549551393852207920565804646956594949343193056151655514890722709327754389678612470629866429723016041951515024196270045371879522297566270825222873024255332738459596004279145678927483355649159713021903673179643492936261078678792536316186588927835348463108657910977605533085185522156643421984297850859568996666573648041255786335524757887626780322037472699828742014355615839553272857542111177737105891066475931558543199599225928197300030188927830762628468548309205515486759658507150055500813533078060162188923539148843725258022783876390129710669376090346910670626429967692905777745452863308175373564959370886452973285533235234321363417987019690905987610973305804078921598049936318434496315031818090644286914624697296821492791925015048604781341354668529181478456944198692645285846871486856970150829972107575555626812014784648392302102451315469396082425372921011675150294445146881788398778439227127675304224978568139659925902025367451359627094524228365129373866467746641509903228127516102210255194078994090395128598935556452455677755765707974714836542615554322526725740147094179729231212962906964844121438653094291313542751925913302815342556552608134288216509833437855290360065444437138758918692354778395246218460780558147107676215593459953987004726120512890599340159776045910692558182901311795665270329589130968402168811126792343644263809400802029679349871647052712257403873236828716705050220227675794861453971279817823515971814905346661280165795535942316631086692169888944680514211684412782431600027567478647965472960228975424931481659088847453678149922130774627870939540854625274117099788697296059393338303765296045528092382023732784995878180706972818806963431617143971611197541755405080296552821874184614292498645609984897553692602827989848681848877997329862343142262044754762882030151476664995046241168182393951176597870507337689934723045253590557209935303721020996559410715322718713271544896272924683412875309640690358479318463349339757784925406585543639669601573397699005334994296876700446866575750145474230729389211138243958903442167823751482537387885196181489599734424131242471656564754501059657215092699322094860149452041253438090)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3050424500459348492647939052688,1911606725867618993231862174865,33797822254624552359059,51628500409012275540742279767194503935099065047265130619114648,422945295861604856687058193835137156364532398535906613008717354461,2228525421439308221874971776478,22717170333583424771511195684869600,247857539806734889492551138,3882326258719940343936451810788,37192960029470452225512,33945143977044304172521,3464738239995748792806533963937476381793701300977397355062263438153194,307104349916928658944431595,769332645050386781783856946346881571134592800336942572,275660471844029208750069229,35126834603619243169262,51628402233514496344170382382742903989370772494871094113900015,27156868263103848158704,276876482798848542256010737,276871021877967608932832754,233350725605710460357809651,287752830210208947914610164,272041074776381591135360501,276872497851709278186280439,297424236767143568129857016,302264662988605082016060921,3525789856442185959491767670266,2446459694656197445091262076411,10304662541237633381672774536566271]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1262962136838168503918767157686778587791755459685816436345500281017228097152437013284824186442996887929170972463679773852478873289868655182406122894336669395331207503842537754030263205898798333237337128506604556944254425138942489835370337035398380788920997792372767072154316010060499186472716862202448472991416437510386545603895872885502267615028809638866790399227775439358088554966425210575850015859247267204218250859012330412140609115463816955487699849761731620455136756506389455835768870762477659507991037379224102535568539962982597780551797841266123024818392635401270928521886288600558514448687341581695171342021356024174291683914426029714385379469544094648505764996721053896076736028139097871896476272879840875632079293041730893596890417352420263718417591294910867407558594243666074486253948338784587606025414484441241390472933235825102397882295620585772421141363670898603426413740770762098065616069899148448669219128314136922558559726330868356790975727012536613005590667613900955800230084238928958384201284302167700357383966736811525357523775641268612109398798578049204023239008026017974276063204382988813223265051978763790448562124662720831712640335055952670117910095336926856245761039821741899836818047912797046343814451346483031158437371992384313161360231845766463229572260464476119607507567246358742164018881812318697144372418839548642418422070646992856431674860205761461128947240133859673569329368920874991806985580021036731926907150026531549466281567596355104552387365033241370113930144952968434690990099200203454053946203718100671955494256239266177366355411994314957851087175793109445231255701180828928193706007911954990179085993118980215574555642955763558526972603119082145661627791140470536783176535419946708101008136306587183501660564235336609393126766491187800258904084130237820064101647455179030840821261444544231378828111447437174669667148153942738638506565497193994993763262375690005371951611936880926810591639682786090775418186556944505908253892079195866706438066782589484103806665356306068837047736738772766189391024427935293366437108355757563940006982329096865450156822124503934389033656866970688608194746142360281814760098041251801003293614400057456661818361873536283190738890011610242879878165720218504792707479967860130356265632211198714021934545864075351626179665410768818673637422123009033525596749212003725702449253225850129101291324714307932748022281747098890182952313238053778959118745390894642745007620190310979068709530710713235381598945380971184902475378443944413997556430020218700452436447542740036968886535753605159937638736871672506207441826937660086756198778071635449056033506347771475814270938662740215142356014817170695476171811243362865876180838263908539099601852817911729813046295483384598725908481652355395224697208221317723888675232146981574244060475885258701115424958514519377080854928927176731188601783320908)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1257893376615922043660958733824,6302307178834506286148004779265711218258554781910951040515,10385831803404904617226887637538309,33832128924828120053757393903425032,10304702164991035931339861804750345,422942081642192428529121009939401125628578986869678490922507343380,28485141944798668985888,1911609143571648241102979339823,279289906552890390252820016,307104350925728376260302387,51629113452142761649627437111209847438097687669939520998250036,430393531643407235837728310,265991427046897935565854264,1267796893830737750308275656249,422941679686981053809435976296155384528173617224188161385177585211,51628402293379795840187804251932273063953399249071931265422909,265992165457110434103039552,295005647258153567937762882,302259054493771569484633670,51628623008659564164366506915000587257710232138926416689665608,32322569069099636364874,6302295194520812542014980459526959660410862999715144046155,307100807313368986607195724,33832128924828120053757395245602381,93912765600725775579923027014682824846508274521680,3050424501049698372592063321692,233350430349677100989060733,696982703574088823093889658419789171922563,296214573077765996479420038,99062617796,2228539928253725423486414689991,3050406366572054293003138373321,51628696580425821138706934577787907831957637791673753797957325,1862055270388235384555915581136,302259202175839142352950994,307093872184388361979369172,28383014320888590859096512312588041422614315970372086441571569983771776727,84415795567535306647334745246839346906,79750602741546913236311881818154816000769408893370488468936415,28383014289622798968335787302129271852819141435292215329659739563322644192,422939871096950754051443745236900229610062220492366835633544795873,28383014289622798968335787302664571420639195271557428887528508931656849123,24015492194255641885658020816918244,2139382853850607218198875576038,2228553225847157128277437028071,31732093114755835893480,299847252377682208361977577,2179031998088632935745348802282,6302310171990930117170157219952831119603456581385472743147,32026574493789018429169,2337507670653596706383847397106,33797912324418076841715,36601583168238294177528,285334978318753916881770248,3644649027684030510063299106569,221260138991747494505649930,15659882301934312215355111972312849,85080409585223917500359771730263807770,3464741532411204038951264939748670572827921222764785252383501246043934,5709682307680071542865517786882694772717393702,2337507670653596726175056697127,28383014289622798968335787302486121897590585575965921248776349367987738408,34387865834813333411625,2337507665930563710560560650027,28485141944798668756780,372358007833314454061356848,51628402296375509088953880504559312234667335644128262688642865,285334092911086967051556658,233349692371847553833801523,1257898213499882300444222691124,1267801733813660833923711407926,3723877190198438989235613898551,10304672454430092253535537210890040,19797543378680824523145540501346106,295005499630151183516178235,1911606724244071301171686971197,5709671416650001301326826543223673085729478462,37488251812315718522689,422942282386848326768287224398116359117415458653789442522777687878,6302322144611763203657355925032048886136579787594866661192,28383405286198231239397957050751815081330074409076112642803051280880408393,696982703330828668123036808334367241246541,30586943388243852785925835039840078,5040556491926010640608654426259981625010460496,93911516584766097992901648394659668343383464908632,217632033277260507711706969,295011107998866309462497114,6302331124078447445484128812609740901348614848922481104731,2456268906358843221425735898972,251482546468226288100480862,93911516584766097992852119912459935938865855240032,210378477620868030871770977,6302295194520812547467474266203577013341915121509712828268,51628500409012275496119009303915769136203299744240641187813230,6302295194520857165291424939654906331020441574957598939005,302259497341767516307953534,166173297392874088971662289904080099200,1911609144161980080254408759169,276877220794718876200474499,2179001770811017834515887462288,3464764571885315426719983676731266487533653875210299271103761542846354,276871612317904150830618515,20852545597970632786311944556451733,308304569089632041884653462,696982703249649497591336151901919766648727,3723877190198438969443599292313,422939871268608216119018260193922799122304651187002377362530932638,6302295194520812547467474022814659345176021993677164681120,6302295194520812542017639240096504272173605337295431702441,3464771154707013733672551085078185409577403651376952883032766532589520,279289906697023172663285714,2228539928253491229706305443796,227305653713693358209013718,3464766214376863995764018218588988414928799902168156429412330408024024,1350402613417602359836726969239567867353054,51629088887299968042063888707189805517530924746206590417541090,696978715322273208254870365990496103864293,279290349400862145136531431,310727143257449552709818344,2831117512542159634296366356531899907063334131950153502756892820924156703992485887]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2729337978222358600062887072324437330313649816833212463462778751938523346201227736305376467891805234372026387591333524270351179504671915420242125375628545967650317398041351356022270403395213121615201563602875256611514157252152739978743984167882885848136429460029784307620753926890821721416322415321483647772864069649536115745211151423424125835308654296204910140551861151233343450932480784355185673411615988492185965172286001415138044610441774869866659546968495200018796942590535909443032059019043539380098959766389536584887287549944310679763772187982817636006699028473058513817362077059013204826836747746159531731871873276142892766803411110556130528339499733481024514323169528739003336192028944442672575512831926837252882184230549618671312172684148712205352807669818870215813799880101356078340907859593026758462885421336726782569528393994597793789589324337952770707585546685278536075757084007323548387039273499169265749985539599740555675373093757796814439364081536329486126757128630668874179887558029709475926290443558866470082218955493418182997628764309860425273104692346752948814351778652138889851317813277643595732908233697493878672962775550373199573739896864279444591628978962481398018319513226309811958555707697623616438132230329816262872514259157764432258645926600154854255097659932545078363687893125817218730190784527978495087038366598909415051347166444276870038200325998779134563896830784411999459466146175572439211261489451729301457531250633672353433624195201752876946759972118618593815806650467754054099684391822540432160343422542706964000271928621881461092917637867507041632698425814691461819097890562936954204346580441467048659946711536200853040669274035170755984602355625038474902235360488915619150246425667563676768320148550463669639142487588270942196819723485291778229810268592916887671890769557009692013149232489451556151791327149269294999490331110845082034596596265116987310842677264199331136331663361905118203809019398078746877407367883688818763585838289564512617664736692147173953300365344704003375818614683734587789625684055379683973634148647574548901096692129718654392576465981953468445469157528039248885683765311895378364435422915651405751324687598102139120799472551305733378015180994515184991518760110297385960526970298731136100836074866726258299920440906596181670487342033852819643652798010943618468596818622361752656631622680363153397102258304044896113192331014012610410074638074147592582138873401533545863926286683463577763865102515585725619380330684441038536112533984000075499582741157737511060420169157203875600656154327983880861444282623177345928699666555628645876123472162134819525759013935224698590770167838979191213286985526733347880579523993707763328323265952969537454966235184357168681578222742856554621849846557707995630624156989841884830432636927895146034459388432220462106161465824299558953753583988004744423693033768292831418999334867212205596265936887916446812344682373389539883435578037481929886798126333218658993690786741306762748120995390309394386810101120380905913158252946364071767982336579474209764849552554294074340040957687861656099280172111407738068005177926170569343116793498218418723191297089375524058113244912079947171935311350022945304038564902985421239691093391342269872365274011571589860547510874840088135742821298404065854047302247126803373751731044700797456421678350192145119381261368324534291588331810688558326769506879308294944922641277439312091578959004213749169868891369073834672938934496136968)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2179031998089119331102979889471,93911516584766097992891744874049444637126176315900,232513653060589969349841868958652813983171885740956932713473288346399201532415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 50637873832601185424031590059192831522845685174156802459475217590281276702381443311324578408919535980882241883310521385437204700353409350179877866707921753820364235082838762518194221740908944959880437587117827285690412835426550132353027958076477384193433507752134665804967269839575787611693532624431068508841732521942080189802910720012840484973071521530663445529156277529686870230486892518810095695927705680192345766966980370624897953895466398872144195694343400220430598183353218041729862254512259666926729093811641669116196773255346135749046138103437602792524033677148618248814387696331840263434063313130158625256087307333439142187917927300390776469284864290046227483741503559559523076014222468507141929782615436376110600189431794892605384067945206281338928915526659427261715655014709914850510764758895290771034939893986107882105640749849608174806799743090535869992735303562424154946564169519210083976951846307139308598213645823541747020833224349805887354174981323467711716194121108868795955774016365755556518649197792771438898127056164072902652629314147152182027058228629177631339192185962745465606061792387446823156849525246481112004262277369248050157869120262715152123967804241219720428460211945728418975276124723814159088260373100439804554914876311368785163420500821090654060204140981005478631092664120055007496714773070042294867057010296383005943328724568918700099717014616059677388974615691548593219909803644993927075839282757076736713691232228654887725816464602572285396882007318948163732950194854441137768674704795411889334910727049375394638587946020054367066436939583324231239018761072808065767588645352753349808341684733050302885076400564922058602801457917826969931160438271954302323877145594708666901361607629652849812422847952347040986327721034247700068114888882128972676429153851730150560491880210745712479284563420521627759733392379992327879167316139500036512317036021149823390068088529264761911984126438995437376160606879470183611409380574758103515265048822373539872438738585106716579046834368851621130893868975572646228778950648091036895483235562013114720509153290096622430670909642526705352611995612302124298540595081334110971083361693495362029732174731250939933531473032712805363137495345232166316029377310251643165520088187232023011343714230983781592771387032653172961118056749425966909184633655529523051460567691756531025926963324390296913945922726395379647415167012934324849684178499166111728410028598458504279261020855520927077601001738502665228187469742843076741189813244051639722670608581377981490896267015957656817933729475883635459307416625046433444638711555935066197983489937145671563693927593783922353121404272447895404852340178237392603403099128767682388965891977045420697066106021706621841566529217701115761647105534471980527982831724502407673912956552040)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [295006385127916516319828499,33832327020622881016240913838119445,31436729082983253711382,11463808176851330321393081044001457020297583245,11463808176851492620302126729956810139788155534,769327529973176428063028446078176150040666938098883268,51628672048512852520294415236879530464807696434539695478971079,51628672048512852520294415236879530464806663110626793082886856,6302325137766625824619276058879919666542299640184928770761,51628402233514861898067353770429338973152507264380807442373322,51628672048512852520294415236879510652930331266083877998074571,769324606791321568133220086445894540666525075807443661,93912230382841010844967625321741002827315432168142,769323143862403874758174891538232962730220043141159631,93911516584766097992941262475621436434218770275024,93911962773898628477489919639566813359202312166097,93911516584766097992941270939725703387891547544274,769327530240807161809158821687425154325393512139627219,11463808176851492620302126729956810139788155604,11463808176851492620302126729956810139788155605,93911516650104300450326776988520425461056248519382,93911516584766097992921459063393858844976462731991,93911516584766097992881841354621398069343784573656,93911516584766097992852117492837913804834956679898,769324606791321568133220086445895426542586178093488860,6302322144612476827503708904923050755257726562009051601629,51628402314331883446789879079681751349635659566363319855258334,9735180998723988432166977761005226562593921984054014647007,769327164419186897213327012222621805051962447526927072,51628672075462942935683717033212613657341959154944451714259681,769327895170005562664786114065037129905588170116078306,769327895616216494534888372608633333396148426122762980,93911516650104300450326776988520551561845814893285,51628500409016660268667170972967966154183869284504145661041382,51629113443159641300489802077152373010606472772035982839290599,51628402314331883357586898284747883167556985159729538154142440,769323143862403875423275726682300424754378720356375273,769332279674917556038479320802278260518668285924121324,6302295198905585090183295976261069959291109645909033786093,51629113407228621851662352642402080985984347433296271001295598,769327164419186897213327012222620771818121537678252783,93911516584766097992921455434993014465008460143344,6302331125540261369471061349827619421515818659184593115889,769327164419186897213326942893142868558367626628471538,93911695164956246110012233300205737725155987462899,51628672060497167373797075983781271245071040729128972294855413,51628672060497166169420718328350670983708658743645012474764023,51628696580425821138706936572035688368824391162180799026207480,11463808176851330321393080748060843539736861436,422939871096950754051443745235570839354979921453106469121850907391,422939871096950754051443745232911734247067350733915012365402905345,310727143599769303879654159,85080896432399606900838214405924559635,85080409486185091712195228154347526933,310731423478581585657076502,769332279674917555373540725119535278232115231929441047,2139382857244862179753859848984,769323143862403874757606914739852812698595609055370021,51628402233514496344186719924688272166310765752776422837230376,28884667045412752040769228589112105,6302382013200396048730109858627241648910696632618365262634,422942081421417288577047291559090063957481738744316047693702273835,93912408788802599089952755189635544784949130599213,34387865828215995046771,84415876746694950044855696171990293364,1911609144161980080254408760230,769323143862403874757444596033437609351982764600368083,2476144861367694263810945620948,6302295201828588359397924268937853408619756082368800398293,769323143862403874758499340759995634630077623800470487,769324972166845244375028529865573914173770006263012315,51628941767728045005941914277054693939411611308467114195852254,153191160541335672099857090476710051665287225642738385298720011922008056798601177450290146,6302325137766625808282398078462618301507616976049089584099,769326433668504356007885665181900032239279415921777636,1862087911828140880508190333925,769323143862403874758499340763622412034878315796143079,6302322144612521565124333509974501957347385827441755069417,422941679686981053809391353023034542356581677248231004619874278380,6302310171990930122614675090687846535017792573865444285421,37488324131594597604334,302259497341767511475592175,93911918172426841095002084466357979080404124343281,6302322144612387711644506121645804509074383624736414669810,422939871464767644253547312979776152150712507321295354868922620919,769330087422461559019244628474580984514835679917939705,302259940063625287484906491,6302295198540209691740270926845188175309505324252673645565,232514647343474066314642398002921359025871859580672207324241302487980615965695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 37921289131254704028245701323070048520341250449635562717698091275859149544108750524665753352296427870052183000604301999641607666516214855653517436142620666492006906819876578668885168092067793568913411353273958423477232952494092643986060261107335475497020901525091295708418835229902182328174377009783944586802587609840826949709714133821987998085679788205522194156190972560174140105776792333992474860494148289474397255315604604000928513104325462410188093319905101472712701364002911070018701979084180273628146592465700247066946818562860913610555277621960587153416123310348333615122038148504651390785432928478384126688322052320605850251258774282283834959878854882862999099699656596969414858872471225087256337016214108731276310647493045074401162471003811624889214579808370372302458858399331134544448778489157758484938080905502449558812473656812009262880611467944345970375941285940921187704709124273967114407063584571400579331155397732549837867792406433623102309561150101046809715360064798026291519902264606834353643627830495367148965377135430499978066069322899916395088996307764878280399137490772808361163048839702281888259904025739362884497026141178998173520468406277848621853755055907858744834862505962166448358561746206811762725841153083747354266735083508793939813706943074304002189067302972458150760970434511768204837315323304489961839423357511292141389975409157155349924061305759039637738934733084665128218321949308997907788477101240519541605081085517498156619003181858997664128425925919888952034409959118847123983464002054032037057622314108692283278114916498538583473634375663137968188125888693230864304394187529785149611578602812532787345525620423948811656332957730846911646255627058007195502700735589309045226343835737964427001441323068927355238812862514035035464544585435898484950586069076443680040042083023371475889235929598123391439552154532911129312234987249181175432696554834845717862469583291619080596015093829974336453448277654382385858265665635827857850062670997209072593481676366916616681543405198905827793158086191152531343200981273382791635767240948307219068939675107675006168671584665447236958352891567866615706026319795365397278050060930810431392851556716733399809720816207267491033157724759459437501483720904088078989748074857880876227054464711122252953631006317549699686424452095394170074372203291589099569908711020995009412604798801952488694292903862387792359579204212625725855072161781582093321891331044516103739138106467679676909427403198857628437004901116442356349671733341487314091175517331418554552993061887927383861114882716324321519467439941775383659723408011179094914420716936674810512050260181188349015754295066520772443203173621374033862738908177816179742074769512760441196730319167873242688702789617270469317057840767756027844736598193616491660183090270757034795792240050685347517355470010759897157138684825958358420771548914603616813042412661173889548991581105515961494383413098717976356455528707326011330592673738628758392684170981415926102873570677688179371479530015324307913632437950610250632044391141388603403844295640507666302282989897619683973549920434983958128183323901569446222825867210875062703167594947843034624855029216154271079755383261898254064425034307223810291980786354935459282641757757998734721991866149849703529848005300465034708743159172813549338998992618427438487378358097284887647216251175569263526821720719735403511319839829301016291352339945623528)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [93911516584766097992980876557321506633566685273097,51628402314339191088781004784888601154111303809452448498883596,769323143862403874757444596033438642675895666996452380,769332279674917555373540784540657164272756347976850476,310727143257405572244053118,769323144754466352465566927360577808669331232358964537,769323143862409321934988395953967762783857392609434942,93912810202216172641169294368459843228211780820418,422941679686993034835464714724186308163803127722823970348028173765,304685908990675565065706950,310727143257467144896126408,93911516584766097992852117492690375881042299231691,6302295205482342452725181564397541844505098252546146082252,51628402278414019073919349728976581071874325943106575480954317,93912720999235378518676728225586518295851723333070,3464767859077829614372966015706858409225278714841508949224979717987802,422944893562994741079234048054178548293456168601457392041241910756,51628402314331883357586898284747902974597466061789354316307941,769324606791321570127386747233359154329556799953608169,769323144754466354459733588151668313987203335781129706,6302310171989859539837181260283484721019415836403428531691,10385792173606578578142231270137324,11463808176851330321393080748295105487150816749,6302295205483457636993738287099600175357606709650003369454,6302337113678067969076653361251823533386599057269038816751,93911516584766097992980876556878658675008089660912,93912364187312202028706479371753917176001166876145,769323143862403874758499340762413486341364476187811314,272039746358558318350081527,769323143862403874757444546479563392164758801383464440,422939871096950754051443745236900391948572048070306480184515403257,28383014289622798968335787302798375895155396388501540169686291868337872378,422939871096950754051443745237565168245365089654842407387028299259,4071374886610843559748770721885191826297657922934796159091491394330108,422942081519592785259894524545848696698547380599407504375541964285,769327529973176436703010418680129323915412829921123839]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 86645674244750885535400092899438857030251533651402722485110988769518011082416141609835325342388309486630864610095306131348702207867783983796841782826463180458213874413439642977291427647619649429667854605854761241410460932906890300572264918043038587331717153902819563078521714650884689542272470857271981195376234826391248200463455936533034538267419317958800536171768791454363721234508793733962030789591790689652533670196226318189793207624498348922230116656511469447759469006523221391133352882697713654411961318200841505710469506643822482273640082602358112031419612208042060759722687070088690438515808533501492550662846380845560627577059919356879354510165706460421936405092969160715571008047096006000854491544628470764393078656262939370945321970080777137239507964455231494070072377057414401009535352772285923162233860104422795784507202772744348667159117600791293932528790077619820320077080731363577317841935810239118444852384575676527745881109841642326345795362916480162046092532669200281485299938439952749060527460815841441881102792070680421757512922929597693221822833012637456123042442709700641756746650637108150146597353902204496852316919077235844000318258665635406586137013109924615372031067749155319773790903318102655510471456670371597104744410042093108738323868291052890129089611601466771392187802822119096268792767599878728083659538816839117882726449737437527540788091509622436240445601956598531350460444565829776495142672348480944173407606818134949796842761288089396866556110515115241310441736004384228705438922006152081409792235760089903042179273846715711526488234279232550690092451967257229236555147161944502314130385546128478928529420659849461591952477566264923143528761025908907329692415667841360591593626337932040684068696757837806112735189368150520729487502373531016648884761907207087765849779275857777375502010428483230087024807630623345780707693547504250961141642232275752478802221883144303992150503662543152595892391481820415037026162177794713928492178516976945308268235097310611140889126089994658843604205042718764735408142801285071254605026807735159508635268668000084342951282612673674723556589147600556199003991229650196910185528052644330310941921560512012381898606325682890929693702600487698304925277097025724280944731318466135885675606270954605472062400374512115808054500038796539999200413801530024740890513947486329657656661838617859744486281640499495129497113251310200634091805618732471099819209211081504422590323020801294173910978208263036219385719271581789206445480422065704952178990933506300463662253221664781161190692861332637312041321745334162376654161458128030781889297631821978572678233161646835826470341567891404573827488868954119591774811494412807290119941139474205454548506137651025231369150794586629142403758532036426081938449435260457403252645468158199017327269834772632672831460104560596668201596359198109725662324818081561535199788896021142964933044102156325974953149286194900585939449162684692334076589151623188245692738029888489150760600047599025647289871734840264586759442518115626529264920744547035671460)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1399390646588297158373178802253511544577968]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 433 s7 7680 (Replay.Compact.unpack 433 7680 68905210901095197226881447643688005022046080418782512094794956211297362279437707373438429983605200122156762102068535920415385925385147217516789843657637956140187255496967607323168845168539246339723134370021335330145241909610061974627088659498532335053117706269244118167365710180018365634032623135453730836123287892344636599879594817438420854033213798100044777235437479760848739329809501514590413598676758596441031972744099731980581955739857741663037677513314508282790487760464864090277848478841406706470894057692976743996538552441283250788084181475190076951656408111086312395034530909128638518176361517399267997202513446039065316081145505637880675488700793947781624685577034069096951274578288782655908305787256087217055726782295463938656334849280511638010880667324147050291390099634003962225335335933775549953158572309630007314744396563864271413875494208476243600762400891361585127546075954487371004292530272024149792299151163775796853454621533123084265419986461188054016850997939408952590410328745832129251923113900713369319812249209239106682064630285151027440408642739422721720931918272685602023731864165228199433872549410052492424321989445407534779796261899394574317775988389882363865458921046281597018439435520609933309157366919482716425126621886074959448328655680376642383910551034778129101051025073544097902892783319108390757672041384187245467815796792249127188688554251363282679621364336493679292680084800078841583024726029339313844230407518824513694072854811100841498285842927998143740759853852618891506590897276299561563274256344884973912304064135473037391108578857356448975588067653945242559606238963062195287837474002013544244418076966056577581202619760482694320378924563752036685629982740862093902284785233414027845019676553581264791787117521973629535188823863168702468911710508343099345286044055611753953989504326294137082643278869502072405222611829118988009465318068412789499251960837940544754547527869531349926323393624398722174514915237280345456068623748112609499001372108697647051646506516653517274616464081483053520154670001318231202272375027516847912978261944384260373916874892329771495172920869678246887875026610835382240867516471408416253719159946659428533405168921638344964070249161458977975175773981900760129177909499697485505392586569958353397432133175187397035018120146498096716050176084315778969086459033045526275568143106246732187182496407785525401735534206438529107523518)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284194205872845368075154365065030175686654286417877738109009920 := by
  have h := step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))) 8112
  rw [show get s8 8112 = 231584178528552284194205872845368075154365065030175686654286417877738109009920 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have bit9 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284194205872845368075154365065030175686654286417877738109009920 : Nat).testBit i → i=41 ∨ i=44 ∨ i=113 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=193 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284194205872845368075154365065030175686654286417877738109009920 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284194205872845368075154365065030175686654286417877738109009920 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284194205872845368075154365065030175686654286417877738109009920 : Nat).testBit i.val → i.val=41 ∨ i.val=44 ∨ i.val=113 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=193 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
