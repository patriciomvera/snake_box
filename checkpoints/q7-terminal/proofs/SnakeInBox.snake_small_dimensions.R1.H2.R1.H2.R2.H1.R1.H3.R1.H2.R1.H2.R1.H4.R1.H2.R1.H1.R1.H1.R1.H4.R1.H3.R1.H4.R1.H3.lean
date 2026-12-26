import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 1275125763)))) (.fork (.fork (leaf 2348867587) (leaf 2348965891)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (.fork (leaf 1089541) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37935634227203) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))))) (.fork (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 108312969388163) (leaf 1105927)) (.fork (leaf 39033266823171) (.fork (leaf 39033669476355) (leaf 39034206347267)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39035280089091) (leaf 109410601984131)) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40134926016521) (leaf 40134926082057)) (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 92918464454789) (leaf 92919001325701)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 6198790635083801870468)) (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (leaf 1138699) (leaf 41232558546947)) (.fork (leaf 41232692764675) (.fork (leaf 41233498071043) (leaf 41234571812867))))) (.fork (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533))) (.fork (leaf 24740957888517) (.fork (leaf 42334217805837) (leaf 81000833945388945089052676)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))) (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028))))) (.fork (.fork (.fork (leaf 7527046280383705464964) (leaf 7527046286980775231620)) (.fork (leaf 1171471) (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938927759) (leaf 7600842263877932630150)) (.fork (leaf 1187857) (.fork (leaf 44531361882121) (leaf 44532435656717)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015049) (leaf 88520417976457)) (.fork (leaf 6493974569610265067656) (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008611373187)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 7748434236364146507923) (.fork (leaf 1220629) (leaf 15944596496403)))) (.fork (.fork (leaf 46730922074131) (leaf 46731190509587)) (.fork (leaf 15944596496389) (.fork (leaf 46731190542357) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46731190509573) (leaf 99516071190675)) (.fork (leaf 117108257235091) (.fork (leaf 99516339626131) (leaf 117108525670547)))) (.fork (.fork (leaf 117110136283283) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))))) (.fork (.fork (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822122132367603810436)))) (.fork (.fork (leaf 1237015) (leaf 30238247673875)) (.fork (leaf 47830433718291) (.fork (leaf 30238650343447) (leaf 47832447000599))))) (.fork (.fork (.fork (leaf 47832446984211) (leaf 84023517438318590189256710)) (.fork (leaf 87421443301523) (.fork (leaf 118208171548823) (leaf 7896026202252887867526)))) (.fork (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))) (.fork (leaf 48929945346069) (.fork (leaf 18143619768329) (leaf 31338296188951)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 48932092846103) (leaf 31337759285257)) (.fork (leaf 48932092846089) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596)) (.fork (leaf 7969822190145161576584) (.fork (leaf 7969822190145161560200) (leaf 1269787)))) (.fork (.fork (leaf 32437673631771) (leaf 32437539397651)) (.fork (leaf 50029725442067) (.fork (leaf 50031738724379) (leaf 85232590831888008332066826)))))) (.fork (.fork (.fork (.fork (leaf 85232590957989897477251082) (leaf 87421711769747)) (.fork (leaf 102815008792731) (.fork (leaf 120407194837147) (leaf 102814874558611)))) (.fork (.fork (leaf 102815008776339) (leaf 120407194820755)) (.fork (leaf 120409073901723) (.fork (leaf 8043618171440365453450) (leaf 1286173))))) (.fork (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51129505521677) (leaf 51129237020685)))) (.fork (.fork (leaf 85835946946058649289785356) (leaf 85837127537679366701088780)) (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 121506572230805)) (.fork (leaf 121508719730837) (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)))) (.fork (.fork (leaf 8117414157133615939724) (leaf 8117414157133615890572)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 88521357615255))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122606218043535)))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934)))))) (.fork (.fork (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18143888220177) (.fork (leaf 53328528777241) (leaf 53328528777233)))) (.fork (.fork (leaf 35736342700049) (leaf 53328528744465)) (.fork (leaf 87046201075363972919820304) (.fork (leaf 88521357631641) (leaf 88521357631633))))) (.fork (.fork (.fork (leaf 106113677910173) (leaf 123705863954589)) (.fork (leaf 106113677910169) (.fork (leaf 123705863954585) (leaf 106113677910161)))) (.fork (.fork (leaf 123705863954577) (.fork (leaf 123708011454623) (leaf 106113677893785))) (.fork (leaf 106113677893777) (.fork (leaf 123705863938193) (leaf 123708011454621)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 21442960056323)))) (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 54428443107331) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))))) (.fork (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 98417499201667) (.fork (leaf 124806046703747) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (leaf 24741763391523)) (.fork (leaf 55528088969251) (.fork (leaf 55528357404707) (leaf 24741763391493)))))) (.fork (.fork (.fork (.fork (leaf 55528357437477) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414891845003001860) (leaf 95119098552483)))) (.fork (.fork (leaf 99517145063587) (leaf 99517413499043)) (.fork (leaf 125906229436579) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 8412490009117514285188) (leaf 1368103)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 30239321546787) (leaf 56627600613411)) (.fork (leaf 30239724216359) (.fork (leaf 56628540153895) (leaf 30239724199971)))) (.fork (.fork (leaf 56628540203047) (leaf 88859811084653856798556166)) (.fork (leaf 96218610196643) (.fork (leaf 127005338443943) (leaf 127005338427555))))) (.fork (.fork (.fork (leaf 8486322021408760414342) (leaf 8486322024707295297670)) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 22542605918217)))) (.fork (.fork (leaf 57727112241189) (leaf 57728185999397)) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)))))) (.fork (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 97318121808009) (leaf 128105521160357)))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118005452542083208) (leaf 8560118009301034123400))))) (.fork (.fork (.fork (leaf 8560118009301034107016) (leaf 1400875)) (.fork (leaf 25841543503907) (.fork (leaf 32438747504683) (leaf 58827026571307)))) (.fork (.fork (leaf 32438613270563) (.fork (leaf 58827831877675) (leaf 32438747488291))) (.fork (leaf 58827831894059) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 102816082665643) (leaf 129204361732267)) (.fork (leaf 102815948431523) (.fork (leaf 129205167038635) (leaf 102816082649251)))) (.fork (.fork (leaf 129204361715875) (leaf 129205167055019)) (.fork (leaf 129205167022243) (.fork (leaf 6862972516324592599178) (leaf 8633859947400709554314))))) (.fork (.fork (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266)) (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 97318390292645) (leaf 103915728511147)) (.fork (leaf 130304007577771) (.fork (leaf 95119232770189) (leaf 130303739125925)))) (.fork (.fork (leaf 130303739125901) (leaf 97318390243469)) (.fork (leaf 130304007577765) (.fork (leaf 130304812916909) (leaf 130304812884133))))) (.fork (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 6936768500368374268044) (.fork (leaf 8707709976289488486564) (leaf 8707709976289488486540)))) (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 97318524510375) (leaf 97318524510351)))) (.fork (.fork (leaf 131403519221931) (leaf 131404458762415)) (.fork (leaf 131403519221903) (.fork (leaf 131403384971407) (leaf 7010555477762724118670))))) (.fork (.fork (.fork (leaf 8781505959783715651750) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750)))) (.fork (.fork (leaf 1450033) (leaf 26941189365801)) (.fork (leaf 26941189365777) (.fork (leaf 62125695688749) (leaf 26941189333009)))))) (.fork (.fork (.fork (.fork (leaf 62125695688745) (leaf 62125695688721)) (.fork (leaf 26941055115281) (.fork (leaf 62125695672361) (leaf 62125695672337)))) (.fork (.fork (leaf 62125695639569) (leaf 97318524526761)) (.fork (leaf 106114751783085) (.fork (leaf 97318524526737) (leaf 132503030849709))))) (.fork (.fork (.fork (leaf 106114751783081) (leaf 97318524493969)) (.fork (leaf 132503030849705) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 106114751766697) (leaf 106114751766673))) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 8855234388183685070992)) (.fork (leaf 1466419) (.fork (leaf 63225878470707) (leaf 63225610002467)))) (.fork (.fork (leaf 63225610002451) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133603213615283) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213598883)) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 103915996995749) (leaf 99517816152213)) (.fork (leaf 103916265447589) (.fork (leaf 103916265447573) (leaf 101716973625493)))))) (.fork (.fork (.fork (.fork (leaf 103915996881045) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 1515577)))) (.fork (.fork (leaf 31339772715033) (leaf 66524279136297)) (.fork (leaf 66524279136281) (.fork (leaf 66524279021593) (leaf 106115288703145)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 101716973658265)) (.fork (leaf 106115288604825) (.fork (leaf 1531963) (leaf 34638710399027)))) (.fork (.fork (leaf 34638710399003) (leaf 34638576050203)) (.fork (leaf 94902964506261946789871642) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754))))) (.fork (.fork (.fork (leaf 94905178124558541550600218) (leaf 94905178115550791936065562)) (.fork (leaf 94905178124557991190806554) (.fork (leaf 103916399583387) (leaf 105015911211163)))) (.fork (.fork (leaf 102816351084699) (leaf 138001260044443)) (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)))))) (.fork (.fork (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (.fork (leaf 1548349) (leaf 33539064438813)))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 68723839311917) (.fork (leaf 68723570745373) (leaf 106115557187765))))) (.fork (.fork (.fork (leaf 106115557187757) (leaf 106115557187741)) (.fork (leaf 139101174472891) (.fork (leaf 103916399665325) (leaf 103916399665309)))) (.fork (.fork (leaf 139100906021045) (.fork (leaf 139100906021037) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 103915996946589) (.fork (leaf 139100905971885) (leaf 139100905971869)))) (.fork (.fork (leaf 1564735) (leaf 34638576148527)) (.fork (leaf 96114251527134608856825886) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 105015911243935)))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 140200551768223) (.fork (leaf 1581121) (leaf 96718788228420168508112928)))))) (.fork (.fork (.fork (.fork (leaf 106115691421857) (leaf 106115557105825)) (.fork (leaf 106115288670369) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776)))) (.fork (.fork (leaf 9445602264933595545760) (leaf 9445602264933595480224)) (.fork (leaf 9445602264933327044768) (.fork (leaf 9445602263833815416992) (leaf 1613893))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 55531042021381) (leaf 97926090784102505085681668)))) (.fork (.fork (leaf 97926681079912863791333380) (leaf 117111747322053)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (.fork (leaf 70) (leaf 198))))) (.fork (.fork (.fork (leaf 5839069255) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807)))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 13490512007)))))) (.fork (.fork (.fork (.fork (leaf 15503909063) (leaf 14430036103)) (.fork (leaf 15503777927) (.fork (leaf 69521130762156212991049862) (leaf 1646665)))) (.fork (.fork (leaf 44535120453701) (leaf 40136939708425)) (.fork (leaf 48933703852103) (.fork (leaf 57729796874311) (leaf 44535120453641))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 114912455614661) (leaf 119310502125765)))) (.fork (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063))) (.fork (leaf 128107132035271) (.fork (leaf 114912455614601) (leaf 128107668906183)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 8560262142083443753096) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 7181279307) (leaf 7181393995)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))))) (.fork (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928551710789) (.fork (leaf 51132458688525) (leaf 114912724082885)))))) (.fork (.fork (.fork (.fork (leaf 121510062301387) (leaf 130306155323595)) (.fork (leaf 114912724082829) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 44535523139655) (leaf 52232104534087)) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 122609439695047)))) (.fork (.fork (leaf 131405532717255) (.fork (leaf 1712209) (leaf 62128917192781))) (.fork (leaf 62127843418129) (.fork (leaf 62128917192777) (leaf 62127843385361)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192721) (leaf 101553310987325458780586000)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 132506252353741)))) (.fork (.fork (leaf 123709085556881) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 8855446076609906966728))))) (.fork (.fork (.fork (leaf 8265082710607389065360) (leaf 8855378520966094717072)) (.fork (leaf 8855446076609906933904) (.fork (leaf 1728595) (leaf 63227757764691)))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 102157552558725185994768402) (.fork (leaf 133605092925651) (leaf 133605361361107)))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605361344659) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (leaf 51132995625029) (leaf 51132995624981)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))))) (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941)))) (.fork (.fork (leaf 117112149942421) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 1761367)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 52232641372183)))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 122610110881991)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 9076798002144061571222) (.fork (leaf 1777753) (leaf 48934106603545)))) (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))))) (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426865689)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509721) (leaf 123709622493385))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 123709622395033)) (.fork (leaf 9150593986187843240136) (.fork (leaf 9150593986187843240088) (leaf 9150562459341049888920)))) (.fork (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056)) (.fork (leaf 1794139) (.fork (leaf 52233044189259) (leaf 51133398212635)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 50033349713947) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (.fork (leaf 121510733373595) (leaf 122610245001371)))) (.fork (.fork (leaf 138003407790235) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))))) (.fork (.fork (.fork (leaf 68725718605909) (leaf 51133398294557)) (.fork (leaf 68725718605853) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 68725718556749) (leaf 51132995575837)))))) (.fork (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 123709890978005) (.fork (leaf 139103322218715) (leaf 123709890977949)))) (.fork (.fork (leaf 139103053766869) (leaf 121510733455517)) (.fork (leaf 139103053766813) (.fork (leaf 123709890928845) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053717709)))) (.fork (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))) (.fork (leaf 9298167940976811344076) (.fork (leaf 8265136760400524181660) (leaf 9298167940976811344028)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298167940976811278492) (leaf 9298154428528259072156)) (.fork (leaf 9298167940976408625308) (.fork (leaf 1826911) (leaf 105785658228184424395685918)))) (.fork (.fork (leaf 105785658223678075989245982) (leaf 140202833862875)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815))))) (.fork (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 1843297) (.fork (leaf 53332555735073) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106389051217826615441096736) (leaf 106390194929471084095537184)) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))))) (.fork (.fork (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 9445746397716005191840) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63228831637603) (.fork (leaf 63229100073059) (leaf 63228697403427))))) (.fork (.fork (.fork (leaf 63229100089443) (leaf 63229100056611)) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (leaf 133606435217571)) (.fork (leaf 8634112179769926238370) (.fork (leaf 1876069) (leaf 57731139018789)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (.fork (leaf 107598678076773038304034852) (leaf 130307766132933)))) (.fork (.fork (leaf 130307497435301) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (.fork (leaf 57731273482311) (leaf 61029942616135)))) (.fork (.fork (leaf 65427989127239) (leaf 61029808365639)) (.fork (leaf 61029808136231) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095)))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 1908841) (leaf 62129454243941)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341))))) (.fork (.fork (.fork (leaf 62129454227529) (leaf 62129454227497)) (.fork (leaf 66527500738601) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 62129453998121) (.fork (leaf 132506789404901) (leaf 128108608659625))) (.fork (leaf 132506789404841) (.fork (leaf 132506789388489) (leaf 132506789388457)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128108474212521) (leaf 132506789159081)) (.fork (leaf 9150666052579048063176) (.fork (leaf 9150666052579048063144) (leaf 9150634525732254580904)))) (.fork (.fork (leaf 9150666052579047833768) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (.fork (leaf 61030076801099) (leaf 61030076604459))))) (.fork (.fork (.fork (leaf 109412288176133265261609002) (leaf 131407546245323)) (.fork (leaf 130307900334283) (.fork (leaf 138004616011979) (leaf 130307900137643)))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))))) (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (.fork (leaf 68727060930667) (leaf 62129722712109)))) (.fork (.fork (leaf 68726792478821) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125)))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 130307900350637) (leaf 139104127639725)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139104396091621) (leaf 132507057823949)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091597) (leaf 139104396091565)))) (.fork (.fork (leaf 132507057627309) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 62129856929895) (.fork (leaf 62129856929839) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))) (.fork (.fork (leaf 140203907735727) (leaf 140203773485287)) (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 8855513644349823500462))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 62129856913457)))) (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074417) (.fork (leaf 132507191877809) (leaf 9445818464107210014896)))) (.fork (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832)) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))))) (.fork (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679267) (.fork (leaf 7852679251) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (leaf 7986896995)) (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451)))))) (.fork (.fork (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 916112505662633731795905560626) (leaf 16577896691)) (.fork (leaf 16846332147) (.fork (leaf 16443662563) (leaf 16443662547))))) (.fork (.fork (.fork (leaf 16443662515) (leaf 16846348531)) (.fork (leaf 16577880291) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (.fork (leaf 68727597867123) (leaf 66528306159717)))) (.fork (.fork (leaf 66528306159701) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 64329148571733) (leaf 139104664576229))))) (.fork (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 2023543) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 66528440377399) (leaf 65428660215863)))))) (.fork (.fork (.fork (.fork (leaf 65428660084791) (leaf 140204310421735)) (.fork (leaf 140204310421719) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 2056315) (leaf 68727732068459)) (.fork (leaf 68727732068443) (.fork (leaf 68727732068411) (leaf 67627683504187)))) (.fork (.fork (leaf 67627683373115) (.fork (leaf 140204713140467) (leaf 139105067229419))) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701)))) (.fork (.fork (leaf 68727731888189) (leaf 68726792364093)) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))))) (.fork (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)))) (.fork (.fork (leaf 9445872513900345000124) (leaf 9445872513899808129212)) (.fork (leaf 9335178535360133824700) (.fork (leaf 9445872510601273245884) (leaf 9445881521099734106302)))))) (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (.fork (leaf 9408965512754617893054) (leaf 70926889590897)))) (.fork (.fork (leaf 70926889590881) (leaf 70926889525345)) (.fork (leaf 70926621089889) (.fork (leaf 3162371) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (.fork (leaf 3252619) (leaf 3260675)))) (.fork (.fork (leaf 3285391) (leaf 3293443)) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3449251) (leaf 3482023)) (.fork (leaf 3514795) (.fork (leaf 3547567) (leaf 3383707)))) (.fork (.fork (leaf 3178761) (leaf 3293449)) (.fork (leaf 3326217) (.fork (leaf 3178765) (leaf 3326221))))) (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (.fork (leaf 3408145) (leaf 3440913)))) (.fork (.fork (leaf 3457297) (leaf 3490065)) (.fork (leaf 3522833) (.fork (leaf 3358995) (leaf 3391763)))))) (.fork (.fork (.fork (.fork (leaf 3490067) (leaf 3211543)) (.fork (leaf 3326231) (.fork (leaf 3375385) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (leaf 3490073)) (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3277083))))) (.fork (.fork (.fork (leaf 3326235) (leaf 3391773)) (.fork (leaf 3440925) (.fork (leaf 3473693) (leaf 3490077)))) (.fork (.fork (leaf 3522845) (.fork (leaf 3244321) (leaf 3359011))) (.fork (leaf 3309861) (.fork (leaf 3326245) (leaf 3211559)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309863) (leaf 3326247)) (.fork (leaf 3375401) (.fork (leaf 3408169) (leaf 3424553)))) (.fork (.fork (leaf 3457321) (leaf 3506473)) (.fork (leaf 3522857) (.fork (leaf 3326251) (leaf 3375405))))) (.fork (.fork (.fork (leaf 3391789) (leaf 3440941)) (.fork (leaf 3457325) (.fork (leaf 3506477) (leaf 3522861)))) (.fork (.fork (leaf 3408175) (leaf 3440943)) (.fork (leaf 3457327) (.fork (leaf 3522863) (leaf 3424565)))))) (.fork (.fork (.fork (.fork (leaf 3359031) (leaf 3408183)) (.fork (leaf 3424567) (.fork (leaf 3473719) (leaf 3506487)))) (.fork (.fork (leaf 3522871) (leaf 3359035)) (.fork (leaf 3391803) (.fork (leaf 3440955) (leaf 3473723))))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3211583) (.fork (leaf 3277119) (leaf 3350935)))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (.fork (leaf 3195205) (leaf 3227973)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3342661) (leaf 3162439)) (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3342663)))) (.fork (.fork (leaf 3490121) (leaf 3162443)) (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))))) (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (.fork (leaf 3211601) (leaf 3244369)))) (.fork (.fork (leaf 3342673) (leaf 3195219)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))))) (.fork (.fork (.fork (.fork (leaf 3490135) (leaf 3359067)) (.fork (leaf 3211615) (.fork (leaf 3244383) (leaf 3277151)))) (.fork (.fork (leaf 3318163) (leaf 3342687)) (.fork (leaf 3408225) (.fork (leaf 3440993) (leaf 3473761))))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3391845) (leaf 3424613)))) (.fork (.fork (leaf 3457381) (.fork (leaf 3539301) (leaf 3457383))) (.fork (leaf 3391851) (.fork (leaf 3457387) (leaf 3539307)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3285391)) (.fork (leaf 3309935) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (.fork (leaf 3359091) (leaf 3391859))))) (.fork (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))) (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (.fork (leaf 3187075) (leaf 3219847)))))) (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))) (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3383707) (.fork (leaf 67) (leaf 195))))) (.fork (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 1138823) (.fork (leaf 9663807495) (leaf 9664782352)))) (.fork (.fork (leaf 10200743943) (leaf 10201653272)) (.fork (leaf 10469212167) (.fork (leaf 10470088732) (leaf 11274616839)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11275395112) (leaf 11543085063)) (.fork (leaf 11543830572) (.fork (leaf 11677319175) (leaf 11678048302)))) (.fork (.fork (leaf 12482723847) (leaf 12483354682)) (.fork (leaf 1105999) (.fork (leaf 14227767303) (leaf 14228185172))))) (.fork (.fork (.fork (leaf 15033171975) (leaf 15033491552)) (.fork (leaf 15301640199) (.fork (leaf 15301927012) (leaf 16643981319)))) (.fork (.fork (leaf 16644104312) (leaf 16912449543)) (.fork (leaf 16912539772) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10469212171) (.fork (leaf 10470121500) (leaf 11274616843)))) (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12482723851) (leaf 12483387450)) (.fork (leaf 1138767) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 15301640203))) (.fork (leaf 15301959780) (.fork (leaf 16643981323) (leaf 16644137080)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912449547) (leaf 16912572540)) (.fork (leaf 83572547584016) (.fork (leaf 85771570872336) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 102264245534736) (.fork (leaf 9664323600) (leaf 116557896908816))))) (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 85772107743256)))) (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 102264782405656) (leaf 10201194520)))))) (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (.fork (leaf 136349643374616) (leaf 138548666662936)))) (.fork (.fork (leaf 92369446043676) (leaf 94568469331996)) (.fork (leaf 95667980976156) (.fork (leaf 102265050841116) (leaf 10469629980))))) (.fork (.fork (.fork (leaf 116558702215196) (leaf 123155772080156)) (.fork (leaf 125354795368476) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 102265856147496))) (.fork (leaf 11274936360) (.fork (leaf 13892911144) (leaf 116559507521576)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123156577386536) (leaf 125355600674856)) (.fork (leaf 136350717116456) (.fork (leaf 138549740404776) (leaf 95669054717996)))) (.fork (.fork (leaf 102266124582956) (leaf 11543371820)) (.fork (leaf 116559775957036) (.fork (leaf 123156845821996) (leaf 125355869110316))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 138550008840236)) (.fork (leaf 102266258800686) (.fork (leaf 11677589550) (leaf 116559910174766)))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 136351119769646) (.fork (leaf 138550143057966) (leaf 12482895930)))))) (.fork (.fork (.fork (.fork (leaf 116560715481146) (leaf 123157785346106)) (.fork (leaf 125356808634426) (.fork (leaf 136351925076026) (leaf 138550948364346)))) (.fork (.fork (leaf 14227767375) (leaf 15033172047)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16643981391))))) (.fork (.fork (.fork (leaf 16912449615) (leaf 123159530176596)) (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (leaf 125359358771296) (.fork (leaf 136354475212896) (leaf 138553498501216))) (.fork (leaf 136354743648356) (.fork (leaf 138553766936676) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),⟨(m.upC 0 0 [1, 16] (by decide)),(m.upC 0 0 [2, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 0 [2, 16] (by decide)),(m.upC 0 0 [8, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.sepC 1 (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.sepC 2 (by decide))⟩,⟨(m.upC 2 0 [3, 0, 34] (by decide)),⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [1, 11, 35] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [7, 11, 19] (by decide)),⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [11, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.sepC 4 (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 13, 21] (by decide)),⟨(m.upC 5 1 [7, 13, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 21] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [13, 21, 37] (by decide)),⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩,⟨(m.sepC 6 (by decide)),⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩,⟨(m.sepC 7 (by decide)),⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [5, 15, 39] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [5, 3, 15] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 11, 41] (by decide)),(m.upC 9 0 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 0 [11, 13, 1] (by decide)),⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 25] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 25] (by decide)),⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 0 [11, 8, 42] (by decide)),⟨(m.upC 10 0 [11, 14, 26] (by decide)),(m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [8, 26, 42] (by decide)),(m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩⟩,⟨⟨(m.sepC 11 (by decide)),⟨(m.upC 11 0 [10, 9, 15] (by decide)),(m.upC 11 0 [10, 9, 3] (by decide))⟩⟩,⟨(m.upC 11 0 [10, 9, 43] (by decide)),⟨(m.upC 11 0 [10, 15, 3] (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 0 [3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 44] (by decide)),⟨(m.upC 12 0 [13, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 12 0 [13, 14, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 28] (by decide)),⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 5, 45] (by decide)),⟨(m.upC 13 0 [15, 5, 45] (by decide)),(m.upC 13 0 [9, 5, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.upC 13 1 [12, 9, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩,⟨(m.sepC 14 (by decide)),⟨(m.upC 14 0 [15, 12, 46] (by decide)),(m.upC 14 1 [15, 12, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 14 1 [15, 12, 46] (by decide)),(m.upC 14 1 [12, 10, 30] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [12, 6, 46] (by decide)),(m.upC 14 1 [10, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 7, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 13, 31] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 11, 31] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 31] (by decide))⟩⟩,⟨(m.upC 15 1 [13, 7, 31] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [7, 31, 47] (by decide)),⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 0 [18, 0, 48] (by decide)),⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 24, 0] (by decide)),⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 0 [16, 19, 49] (by decide)),⟨(m.upC 17 0 [16, 21, 49] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 1, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 1, 49] (by decide)),⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 18 0 [19, 16, 26] (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 26] (by decide)),⟨(m.upC 18 0 [19, 26, 50] (by decide)),(m.upC 18 0 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 0 [22, 26, 50] (by decide)),(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 22] (by decide)),⟨(m.upC 18 1 [19, 22, 50] (by decide)),(m.upC 18 1 [16, 22, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)),(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),⟨(m.upC 19 0 [18, 17, 27] (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)),(m.upC 19 0 [17, 27, 51] (by decide))⟩,⟨(m.upC 19 0 [17, 3, 51] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 51] (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),⟨(m.upC 20 0 [21, 22, 28] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 16, 28] (by decide)),⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩,⟨(m.upC 20 0 [22, 28, 52] (by decide)),⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 22, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 16, 28] (by decide)),⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 52] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 28, 4] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 29] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 5] (by decide)),(m.upC 21 1 [20, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 5] (by decide))⟩,⟨(m.upC 21 1 [23, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)),(m.upC 21 1 [29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [23, 30, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 7] (by decide)),⟨(m.upC 23 0 [22, 21, 55] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 7] (by decide)),⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [19, 7, 55] (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 31] (by decide)),⟨(m.upC 23 1 [22, 21, 7] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 19, 31] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 19, 55] (by decide)),⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 31] (by decide)),(m.upC 23 1 [21, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 1 [21, 31, 55] (by decide)),⟨(m.upC 23 1 [19, 31, 7] (by decide)),(m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),⟨(m.upC 24 0 [26, 28, 56] (by decide)),(m.upC 24 0 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [26, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [24, 29, 17] (by decide)),(m.upC 25 1 [24, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [27, 29, 17] (by decide)),⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 26 0 [30, 18, 10] (by decide)),⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [26, 19, 11] (by decide)),(m.upC 27 0 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [26, 11, 59] (by decide)),⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [31, 19, 11] (by decide)),⟨(m.sepC 28 (by decide)),(m.upC 28 0 [29, 30, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 0 [29, 30, 12] (by decide)),(m.upC 28 0 [30, 20, 12] (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.upC 28 1 [20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 31, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 31, 21] (by decide)),(m.upC 29 1 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 31, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [31, 25, 21] (by decide))⟩⟩,⟨(m.upC 29 1 [31, 25, 13] (by decide)),⟨(m.upC 29 1 [31, 25, 61] (by decide)),(m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)),(m.upC 29 1 [31, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [25, 21, 13] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.upC 29 1 [25, 13, 61] (by decide))⟩⟩⟩,⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 26, 22] (by decide))⟩,⟨(m.lowC 30 0 [31, 28, 22, 14, 62] (by decide)),⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),⟨(m.upC 30 1 [31, 14, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [22, 14, 62] (by decide)),⟨(m.sepC 31 (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 1 [30, 29, 15] (by decide)),(m.upC 31 1 [29, 23, 15] (by decide))⟩,⟨(m.upC 31 1 [27, 23, 15] (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [37, 41, 49] (by decide)),⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 49] (by decide)),⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),⟨(m.upC 35 0 [34, 39, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 36 0 [37, 52] (by decide)),(m.upC 36 0 [44, 52] (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 33, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 45] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 0 [37, 55, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [35, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),⟨(m.upC 39 1 [37, 35, 7] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 35, 47, 55, 7] (by decide)),⟨(m.sepC 40 (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.lowC 40 0 [41, 42, 44, 32, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [44, 56, 8] (by decide)),⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)),(m.upC 41 0 [40, 45, 9] (by decide))⟩,⟨(m.upC 41 0 [45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 41 1 [40, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 0 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.upC 42 1 [34, 58, 10] (by decide))⟩,⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [41, 47, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩,⟨(m.sepC 44 (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [40, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [47, 37, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 61, 13] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),(m.upC 45 0 [37, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 61] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 61, 13] (by decide)),⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩,⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩,⟨(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide)),⟨(m.sepC 46 (by decide)),(m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [45, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 0 [49, 56, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 0 [50, 52, 56] (by decide)),(m.upC 48 0 [52, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩,⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),⟨(m.sepC 49 (by decide)),(m.upC 49 0 [51, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),⟨(m.upC 50 0 [51, 48, 34] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 58, 34] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 0 [50, 55, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [50, 55, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [54, 48, 36] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩,⟨(m.upC 52 1 [53, 48, 36] (by decide)),⟨(m.upC 52 1 [53, 60, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),⟨(m.upC 53 0 [52, 55, 61] (by decide)),(m.upC 53 0 [52, 55, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [55, 49, 37] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.upC 53 1 [49, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 21] (by decide)),⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.upC 53 1 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [55, 52, 50] (by decide)),⟨(m.upC 54 0 [55, 52, 22] (by decide)),(m.upC 54 0 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩,⟨(m.upC 55 0 [54, 53, 39] (by decide)),⟨(m.upC 55 0 [54, 51, 39] (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),(m.upC 55 1 [54, 53, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 23] (by decide)),⟨(m.upC 55 1 [54, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 48] (by decide)),⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩,⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩,⟨(m.upC 56 1 [58, 48] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [59, 56, 26] (by decide)),(m.upC 58 0 [56, 50, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 58 0 [56, 42, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),⟨(m.upC 59 0 [51, 43, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩⟩,⟨⟨(m.upC 61 0 [60, 45, 29] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [61, 59, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 4 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 0 (by decide)),(m.bitC 3 4 (by decide))⟩,⟨(m.bitC 3 5 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),⟨(m.bitC 7 1 (by decide)),(m.bitC 7 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 7 4 (by decide))⟩,⟨(m.bitC 7 5 (by decide)),⟨(m.bitC 8 0 (by decide)),(m.bitC 8 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 10 5 (by decide)),⟨(m.bitC 11 0 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),(m.bitC 11 4 (by decide))⟩,⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 12 5 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 3 (by decide)),(m.bitC 13 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 13 5 (by decide)),⟨(m.bitC 15 2 (by decide)),(m.bitC 16 0 (by decide))⟩⟩,⟨(m.bitC 17 4 (by decide)),⟨(m.bitC 17 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 18 4 (by decide)),(m.bitC 18 5 (by decide))⟩,⟨(m.bitC 19 0 (by decide)),⟨(m.bitC 19 1 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 3 (by decide)),(m.bitC 19 4 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 1 (by decide)),(m.bitC 21 2 (by decide))⟩,⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 22 1 (by decide)),(m.bitC 22 2 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 5 (by decide)),(m.bitC 25 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 26 0 (by decide)),(m.bitC 26 1 (by decide))⟩,⟨(m.bitC 26 2 (by decide)),⟨(m.bitC 26 3 (by decide)),(m.bitC 26 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 26 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),⟨(m.bitC 28 2 (by decide)),(m.bitC 28 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.bitC 30 1 (by decide)),⟨(m.bitC 30 3 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩,⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 35 4 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 39 5 (by decide)),(m.bitC 40 1 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),⟨(m.bitC 46 2 (by decide)),(m.bitC 46 3 (by decide))⟩⟩⟩,⟨⟨(m.conC 4 (by decide)),(m.bitC 46 5 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 2 (by decide)),(m.bitC 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),⟨(m.bitC 49 5 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨(m.bitC 52 1 (by decide)),⟨(m.bitC 52 3 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.bitC 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.conC 6 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 1 4 1 (by decide)),⟨(m.pairC 2 0 7 0 (by decide)),(m.pairC 2 1 7 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩,⟨(m.pairC 2 0 13 0 (by decide)),⟨(m.pairC 2 1 13 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 19 0 (by decide)),(m.pairC 2 0 21 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 28 0 (by decide)),(m.pairC 2 1 28 0 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 0 41 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩,⟨(m.pairC 2 0 49 0 (by decide)),⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩,⟨(m.pairC 2 1 61 0 (by decide)),⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 13 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 21 0 (by decide))⟩,⟨(m.pairC 4 1 21 0 (by decide)),⟨(m.pairC 4 0 22 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 28 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 38 0 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 47 0 (by decide)),⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩⟩,⟨(m.pairC 4 1 49 0 (by decide)),⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 7 0 11 0 (by decide)),⟨(m.pairC 7 0 13 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 21 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 28 0 (by decide)),⟨(m.pairC 7 0 38 0 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 11 0 13 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 21 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 21 0 (by decide))⟩,⟨(m.pairC 13 0 22 0 (by decide)),⟨(m.pairC 13 0 28 0 (by decide)),(m.pairC 13 0 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 13 0 41 0 (by decide)),(m.pairC 13 0 47 0 (by decide))⟩,⟨(m.pairC 13 0 49 0 (by decide)),⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨(m.pairC 19 0 38 0 (by decide)),⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 59 0 (by decide)),⟨(m.pairC 19 0 61 0 (by decide)),(m.pairC 21 0 22 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 21 0 28 0 (by decide)),(m.pairC 21 0 38 0 (by decide))⟩,⟨(m.pairC 21 0 41 0 (by decide)),⟨(m.pairC 21 0 47 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 28 0 (by decide)),⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),⟨(m.pairC 22 0 61 0 (by decide)),(m.pairC 28 0 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 41 0 (by decide)),(m.pairC 28 0 47 0 (by decide))⟩,⟨(m.pairC 28 0 49 0 (by decide)),⟨(m.pairC 28 0 59 0 (by decide)),(m.pairC 28 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),⟨(m.pairC 47 0 59 0 (by decide)),(m.pairC 47 0 61 0 (by decide))⟩⟩,⟨(m.pairC 49 0 59 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,9395867652,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,28589718409231,81366276542480,151735020720145,81367350284306,151736094461971,81369497767956,151742536912917,310099059052566,327691245096983,362875617185816,433244361363481,327692318838810,362876690927643,433245435105308,362878838411293,433247582588958,433251877556255,59379265671202,332092513292323,340888606314532,340889143185445,464034445496358,393666775060519,464035519238184,85771840229417,94567933251626,94568470122539,217713772433452,367281180872749,376077273894958,376077810765871,393669996810288,499224186818609,23356280882,27651248179,19596021812,27651706933,23354118198,27649085495,57720213561,62015180858,53959954491,62015639612,57718050877,62013018174,178140481753152,160547220000833,195734815412290,230919187501123,178140479787076,230921334984773,230917037920326,459649822396487,477242008440904,512426380529737,442056560644170,477244156055627,512428528144460,459649820430413,512430675628110,477242006474831,512426378563664,28725121105,28725579858,398961164933269543421546580,58794086485,63089053782,55033827415,63089512536,63086891097,34536232497912903700571,178141555495004,239714206650461,204529832726622,459650896138335,486040249208928,521224621297761,459650894303330,486039175204963,521223547293796,450852653797477,521227842523238,486039173369959,521223545458792,21745864810,25503961196,29798928494,21206896752,59867893874,64162861172,408630210234900743977504885,32174977212080062009462,208931102888055,195736424386680,490440443531386,477245765030011,490439906529404,472846644777085,490439904563326,543216462696575,208932176760960,204533591281793,200133397287042,490441517404291,486042931925124,490440978436229,552013629591686,34536448719079703908487,230925093933192,244119770468489,261711956512906,244119233466507,244119231500428,525629111111821,512434432610446,525628574109839,543222907768976,525628572143761,244120307208338,244120305373331,525630184984724,521231601340565,552018464051350,521231599505559,525629647851672,552019000922265,525629646016666,516831405510811,552017925083292,31947657373,33021399198,31410196639,31409672352,31408623777,33021464738,31947067555,31946543268,31945494693,33020809382,33020285095,33019236520,26577834153,26576785578,22281818283,3664450022650534889795930886316,66311590061,67385331886,65774129327,65773605040,65772556465,67385397426,66311000243,66310475956,66309427381,67384742070,67384217783,67383169208,60941766841,60940718266,56645750971,302267762492004626020765884,274910391472317,266113224183998,266113223659711,274909317206208,274909316681921,257312835670210,556418657849539,556418657325252,556418656276677,538822176313542,538822175264967,538817880297672,266113761120457,266113760596170,266113759547595,261711418069196,261707123101901,560817241297102,560817240772815,274910928015568,274910927491281,274910926442706,270508584964307,270504289997012,560818852565205,556420268658902,556420268134615,556420267086040,560818315170009,560818314645722,560818313597147,552017925607644,552013630640349,4107749085576597727,379611858025047785011482849,3723878398533908715133967536355,33649887875507965694181,275657520292919820109484262,33946116849130403926249,374784418815867902207693036,2416744297419774144179768430829,295012731564574974149791983,2416686261896018120986900336880,2525699939344351588941450088690,2476109802223759500190707257587,27451673835331179581686,295005647204103767823323385,30506011840789485172599468301488378,311907879299243541086212348,23909610725211147211005,2416152831,4026765569,6174249218,10469216515,36780085509,38390698247,40538181897,44833149195,3490025741,4026896655,7248122129,11543089427,37853958421,38390829335,41612054809,45907022107,129757137703196,120959970414877,120959969890590,129756063437087,129756062912800,411265941475617,398071264547106,398071264022819,411265404080420,411265403556133,391704363136410020340699430,391706724319651455163306279,31289353326164871090472,33650536567599693697321,33650680682787769553194,33650680691583862575403,394124871286943072905269548,33945864629959086248237,191337842970926,200133935993135,186939257491760,472847183614257,481643276636466,468448598135091,481643813507380,481642737668405,226526510551350,235322603573559,222127925072184,235323140444473,235322064605498,508035851194683,516831944216892,503637265715517,516831405248831,2525699939344351588937154498880,2525699939344351588937154597185,2357267556681259372349974155586,110874169668,37635807919851809476936,379619974628471217820340554,93181881081063554290827707446968378520659747344717,305892768649057683332469071,257527913381994995692802385,2079954478262363281442927645010,276870726549865660946780500,116241502549,3733723879634402301873123234135,250568645815296997573304422451714068825,2416740668871139603660973150554,111947911515,114094936412,24339961233939865276169993920581981,28558900489821163078034899138744670,473913975381508598435877215,2476177510334555939557612818784,494455678061052546466845026,2525699944067294602927847412068,3644784427818549221701916823909,2535534551182010454857556201830,2416735834053376898483818205543,295012731600610359648588137,2060145022143449308805405741418,116241895788,1911606725867492890238977347950,116243075439,2416744296976998214624686018929,251485055297462513474867572,291385511383846930658562422,17525913505488803415004384118575481,278084965896596592349352315,31288614639056880046461,126291426936989628764777006963582243200,84567363970,102284104068,116242747781,2347382170254000278630614569350,102286266759,113023685000,102284235145,233350577923612072974619018,110874038667,101210362252,112486945165,222465965398038981542449550,1709784646780773366659653855012440492937616,113021522321,83086161844304760700203810415336296852,478750269027835068952154517,484784271504135513069195673,3723878398533872666537954611610,102285480348,696981374102783342633197795423551758406046,3819501137640591776,3070237586602510439716137669025,2535592580064181918814509732258,101211738532,3773396000105323967912179667365,37783490022612003590568,2535609512110016986025940717996,2198811231504886504404969623981,113022505390,102285087151,27747218134252147839409,2535609513438380717716632736178,470287788290532664729211319,2535534551182010452662828405176,105505984953,8600633083084023788327799076557243,470277161668759962972721596,67797605706495997883648211980384342464,84567036354,680645826161727554313344698854611398824389,2416744297419774144189433156038,2535534551181848309879687385543,24015571433298488652639064568369608,24015492190628864552925920927945161,302266581756288517379789258,105505788363,3763492480381354750471275680204,111948763597,37192869928888724754895,28883300220580992939598538756723152,2535534551181956409468373701074,37783526058004213338580,111412810197,102286004694,3773395998924588214412358717911,37192671763905632932313,2535534550296512689528778559963,83493163485,111950074334,102284038623,2535609505025620494823520702944,2535534548968130914852006564321,284130628156466261864092130,159526589476767630189809071028414845411,3525797111177821447951515521508,1911609144309572040648746340837,2535534550886916610467797373414,114095002087,2991152075268763133932630118888,116242289129,203122561411852428332896746,99062419948,284125610047548079492993518,299846219936483630902153712,295012731672674566863458801,1881880445346907620353327534578,2535609513438380739706865816051,32616672055589132177910,101211345399,2139382855178826834700954800632,1733320387077744279796490441210,2535609513438380752900200043004,34536232493505190302206,309522645611285703714247167]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3129587418961535489716585694187550599946515691077060283139191168525525446266229235231441608662974811719689256306723515751973705168405026311093781652304920100642954885198046080773430094586757868850292722728767284660247149761857210130505160839286790090951588975522303138153989661746752076862368926004130182582747811801382206243089528865764634745271154333067693563329665640636374094084265973378215776716769631955432781796350912043137629906154026800337815635491708395915363080666064533441156278340569835977532506261685754267777463716168982830811031499770314148472214558393522838921741131473561871305880197421680213145768792447370211985200476795251641304606689352987085040707980897343824015389082099520186756887664749826436099783815292208351591658145584535381772241034057986007189891774404751377401568389316746457016687046971864495062187837516896715073676707836682483597629353749777520261745308621242486373897064110678816204899051512088917589265715604463944910789974341029370475288279850398998513506625834711138708104640214795626981371283299804930470153215496123061814450060750782749617341074266675639059989463664399441580306703875101164803325119317357523793349884216097151865878160447762101866541536798992482614333817401599652823494067312008417144422149552322958945437071052521260492664717219741982883698384163273902467771262330593415682959048627916873748594062432373870158407177591840970408257928587071274847155634984342193880763729394068381686249156730116760293115434703573047274390479853682842259257138531077687651098267911401822231747982371115058517991596526428463143008101937229736296942814517978258638422653378837793250533204927621173695318155847769356217537034670366855764995965794332280512740052289031945843515992285269073849932711823400414161721912400521952274747403673778120068235316455589877933280458082745145905941383049710447681772344742746814600833983876590539632616445872515649444116458564357861023442449032938192148856954418147477409191535966286275647291761652646460436930436585088226034425409373898640594736043554986996610527315436991296689838574533431782191260268340733394754809618706477327118148641762149378648525066800301491618943542259059758215408173483065829668960197524620327153396550449254093529074165606745422081211485341019847268929310803915138509140199566029707376998402711695226751912614218716248273547811292639175592415584956583607773610880682487230066671890544351412490995369492633455132198349583106198710623432516339949393905259528282849090452836955114760112180774796632654986365027294284607892966326913855623325850210817689160529143901490249381063679274706991001633088275917229883253129883277363438557566665518559147141095124414148854259786771604635174174042314762182719368190641162050419066231926724888699535602550686058527905064295332864685605893066427820356115631019109428869809035510936948143216388974847164117154943962214104644724631112583882816952772102771473887160964241124031817606304495325395714922549862953574375181727043398687098157784258343434262705334225353332408917275112423075835426112265909705729189817538357344676163588994646227390407478967394097884299928211896776308655399130805974978099328113779296663044443896540642263054499358372502490023691534643597810900922325611038500937273880929216247736648786983297729075416952347631592719161456870193530588873961672322883038796388003825035892673333974683160665937846726214971408278768813669810767565862279656524320539971226590240487209466197203643514372934680241157861821413845272066490882768857126270597844467330198435370386784838124805367418601257101101467320073012477081353735499342619195607277162604818951607642488909307164483718660975963623558554010385088972576639414821809233640325786679394500782222709011152034682461044489168399692414079581102856949422387545473986410689636719396197500958627542940551500969473311412463801846267003145300463639531369058174664363711852645103428682403042348202497649588975580445388709557852921324085340344470223857358727111538349095159831296543561001051085305494109579409489665520856703984081091883372879999881320557771907104652839092839541299352966857369121879095942444963477057455866306461225353724811747634021212799609145808046068942993271973094749224762409543071553371261529382344657893827527552019080477485170121469562240624326382618951555939747464016445209102878636101199958364775551713708181423557920592835570309606272901100627458564116663023045644357820986077065808195160991444575013821257688171937794)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2535609513438380695726400180736,309522645611292299977789954,1822452069906183584195434549763,114094805508,20771713137710892578834817741558282,302266581756288516842918411,309522645611314291016176140,3733781915305984538622387294733,2535609513438380717717438042638,309522645593277903078920720,16815420743458435572145318164672261282710884888,36602664210315653419546,24339961175909654795021939850646044,101212262941,3070237586602492414317411734048,28558900509164714133691706571788835,5397395638355251557166957296275062692178432548,308312391481982579375968805,99062551078,70456386216624323759461067773664432682,30506011840789780536712606355067435,23041728506159402222755218484400684,111946928685,115170382382,3367340786149004507199608328751,30830530399284500837729454481379888,116242420273,479948568225676996370371123,479958604479581744309408309,70457359891139638563532955323616924216,115168023097,24339961175909507221069350174233147,3080141115182015798610119889468,24015403004544226530929624579445311,3733781919438559667073520112193,3119741889989765757008772010566,1911609144309572047243131654727,2535607095586705433272448356936,3733752895034952956850416652873,3773395996563116707417011786315,22716853402797709424417319644861005,22717170333583424789525594194350670,114097164879,4209150892753042071183292895824,115168154193,3119720129029576518541408604755,37635771961429442105941,4129908222390964493305439720030,2416716485631858346873209000543,2535607095586705468456820970080,227305210955793596409877090,27585315141253940271372237661835876,276871759909884336914338407,2773151319101256880726643184232,1851261038411155169046298949344958621061739,2535573237251068093547833954924,268409573888093159636570733,1911609144309427916661356008046,3723878398533908723922275439216,3723878398533908688737902826099,116242879094,25475914766626949163759140548285047,257528946796050270118875768,233350430349688099058619002,2535534551182082505856134976124,2535534551182082530045391049341,2416692306967892101700038824574,28558900523671824005096054492926591,22717170333583424735482398665904768,20771693319789193766449217236767362,3080101211478870072072065389187,3525852721765523720893554037382,28558900509164714133691705498047112,102282859145,102283252362,3773352469772257303686535320203,3773352469772257303688145932940,3119763659953011050723554497165,115169989262,3119720129029576518539797729936,680641837828544599656069614922436250604177,696981374102783336583550534367036677165714,3733773447659456241663342318227,24015403004544226548948421135438484,249905248999747463862172501622948336279,85080734083956028483959120700346536603,11285467573403719220131919738898673629085045405,37783525989826706772640,3367345621852282965716307153569,2535607095586705459660727423650,2337458098053444064108645585571,1822460534600818436611307213476,3763492480381408725488492253861,2069166696128345225447508863902661367042727,2292419178002394448254877134422637060821675,22717170333585490824875045145940652,3763492480381300654490599133869,111947453102,113021063855,374776154674522877107835569,257527913670278155382723252,27747218134218052375222,295010370093037178250171063,2476177510334501825987165655736,3723878398533818651929728488123,114094019260,113020539581,24015403004543193405159708329284286,302259497341767517918794431,109799772864,30506011840789780320504639868670657,2416716485041508486718147039938,4169536812676645655884194386628,37339633152170875228870,24015571418791378817272311907095240,24015403004543193405155310282773193,162184314905398927747515689559831188173,309522645737434884140307150,295005647150053973879329487,2416686261896018120991195828944,116241765073,30506011840787714231125196656087762,295005647150034184015811283,170161874024138517208600243190084145879,34831632655246777520857,93547479497850924593957439666571102936321961726685,2535573237251068064956504904415,696981373615926283982748220930853237166817,111949288162,3070233959382329738058779628259,454574557099129818909020902,2535573241236033231813224600295,658865096222756314780510634852445407810287,3723878399124258614864468775666,70456386216624325530816945786311742198,32470161148251430589176,454574999821002989960434426,36602447773617727247101,37192743583977506771711,37192743713720954688258,275668146031837441188991748,696981374102783361978372380764608531010310,29938104371886057809117016161915661,696978714916565614411619260651752140182288,275657520292891230661808913,250569863037254002317940862994978312983,696981374021574484519590694426090201551649,29856974733472189105270564448539428,30507002209747646145135223412331301,33649779844097590301479,36601258895891119215401,20284846164662158320711406885868332,23909718829193849738030,166172485690399667443894345174160053041,83086161844304760257265753474571834164,34684040540910610682678,33059484033738884518712,20122527447360128641001240997892924,2476113429001218344082526769986,3654553752791684163433583874885,1361288325845743537990507529104133618471750,285340882123624405648413512,16772098722737419833344466591986353492928369481,4540129834176254795,23909772878986988360524,32321614270791040504654,3763492480381300700669818606420,270821817014423907131429717,256314707179050564649096022,5493098635365020115832031020917864967864554816957585265500,295009337021325854984934237,460619186197202964782551902,37191554706249824998240,34240472037204135482210,27451565702741574980452,470287197922664710911759206,3763492480381246595901639005031,459410703171527897864082281,295012731564574974148907885,30506011840789780320504635842138990,22717170333583424789525594193957743,304684728561435151883965296,33060384698677232178034,85080734133505069652937873131429991286,276872497779647279658537849,2416724952245188739340851319675,270826835159379685299524477,10385831803405642649062245852812163,2416724951802412891149093475204,304684728561435138729612165,468280382616925646485327670351186534470535,20771713114740269276732305977971592,170161873895380662093602930052089516937,170161873895362527468438947666086859658,170161873895398799670786396190931915659,6277865081356496836472539883787071979140735329641471087500,2535609512994830127239100830605,20771713109903975630405836535436174,170161873895380662093675003048417530767,170161873905295065691993757286515544976,170161873736906202439910272478998958993,170161873796336997060204840456674284434,170161873905295063478006113296112096149,3763492480381408751883483222935,30108185147923100734360,32174472685761461818265,34535655966782998516634,33945288098829181195163,34535439789602838221724,34535655966783267247005,27451890065298370401182,34535655962384952005535,29517817271173190390688,31584104809011551474593,24795162540335207420834,29517529023204852634531,29517817253581004346276,30108185121534821667749,25385530408289024742310,30107896891158669956007,33945288085635041661864,28485177969164619223977,31436639013189729227690,285340291935891636538872748,340930363327552033328272301,340930363831959589909009326,423142632912737697581175727,442485446296811935570006960,336094069753274360757031857,319167042135229309839872946,319167042423477278177629107,319167042423459685991584692,324003335781555780356019125,355439244338615427194229686,423142632894712303955415991,285340291935918021595534264,308303831273901293110203321,308308554216915279507526586,308303831273901288814711739,406213243949297436000261052,3723878398533872686328894493629,3723878398533908730530352501694,3109856503562975099229216084927,30911660032861337989466484223644608,35049271596843900279592537636475841,10385831787687244639828752843969480,493256788495342665231176649,493257378863210619048629194,4278468280955347790035913348043,4090253029095270880087980479437,4090272371908672979719595070415,4090301392622498481251604566993,4090301396164705704361229620179,4209138803052015969734732485589,4209143638755366494641562391511,115167761368,4248709354123799555275068380122,4248735956100614165207198208988,4248752881947676631531862561758,4129867110352403048884752454624,4129915476241102157048018441186,4129915477421837873158001595364,113023030245,116242486246,475112864947218479671546856,475123491568991181428036586,475121130313705348586345452,106579530733,484794898125908214825685999,108725048304,489619974782594029768020978,489630601404366731524510708,109799379957,109799248886,109798790135,109798921208,109798986745,109799707642,20771713114740269276732305978528763,20771713114740269276732305978266620,20771713114740269276732305977807869,20771713114740269276732307052401662,20771713114740269276732305973810175]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 111160838755025733177861295870867619948402079778648130441374432486059173680333591525111601551329784577610319212096173666299609386903889488700001068449119543644399569986940339467109544178965862133816738567840906906791544898957087515131127578097831323377739619465515419210224767216680380655793332584113494307773653547098775157632182681795825368501902902725927695612583779722649741102654275344122025609483054775265890097851993194749404313247095404919746574196697075418496587375240626845728403605082623489250474479875731513632848912266465841968129347816626494243609157694194776873071803400376210901062969561005676726118431097120416040818957965349085985924377274284355033546300682849642335224533592160556624697770218315588868127195357180422952903380573334291085551397751882839185701455183989039698232411042007689416578119133036712777931178985132053353167991796346010302952323486294558136486004803204331430268784739947275132334804445941582061969190509746127278140586434880123485588470296451742589829496283462259782882632526792463677141827878374495619637815678534930732482733728828348085005878579692981382218085678501932166540262738909905347179324916926306784144644678177306885465476834232313904069338152297076538726884554450915028816707753005889637702349224791468141503164818144080924526275202294620538605810846026269962034047971901868015353172128061526464271635030144172456461400406776170315155635862687698025586719591794742600662057793659755721193649827628008899354982830203534678755871614596481825959825887565209163099601695767980494300254088927005956174448880079537640458678530510627085110323312480136186453391744698796592806870666623807217003084692164306900928505164448768788587940050927089672170689813145941045268173670319464480165091064891660627805298903109882685955772027536246825795101445437113227835549946021816675870386194107704385250629026146868396548857970289893671941536523801263028922462679358902995384980116812484200413712557638109785883772927937454562153267495832814447316712705623272473875940646801238309214841860273175044950093063878009898473812057805992704039380739973087332544631506479291057854416117408513734626144609686468856813023251351551614503083687563319678063718334633363657392364792608966544540920993777899331287574312221106397157010030713172878261015174508398453162539702829234414096705283624622594740568664677061805343520286352604974946685925497018041106480359611350847945600481240627658985251246637748594420823548385445986243709167501648972685248569836311166517825653022380886907552870988331013073565988827004975876025752567418028660949111387301439127442999317812135400459906920290168074983733655818817936717089584740452360431024205415144807060791719025107031692829046584126366090012553313063070864608067853271445263776590579464362956426889464159508982583663070081348528644934598573326466420671324223898657248840828617491053565953969276417365478858993000532626473977530281845936251343206796825210999404044954799361516777817633016154753324539470366118347776542415337456526567753505505112502451704599676267012219878256015555298497675607145317394460061847013698160483252395636659982465105782458646353407412036022368889112106575199340366458586916496092792937470839347671706749379547831102360597141925575980111329317543360871707161761867092640280963328509163447137788770269789429360917228578597112153878461419295557714692645323800069840286017386942711038491469624799578070259607690075631618136482695437868965531241384523851348472609953593883164241254851011333611388967932567117567390107907874757689202498999888880448686498688965975901128457594810618851831702180845436309519114391674494505577258223665260711834319762339194627570055667867624013937774215515076231450217236113284960141434589962292992492409453191809388192363437681684475745374975380982710039316294911729564602799168404435788031230738354190565704543988084272216569124862215473704866365580481105105493838727161230392137193172705727545392206351310700799937452888084087387521437112360203911785742478)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [20771713114740269276732305978070016,20771713114740269276732305978135553,20771713114740269276732309199885314,20771713114740269276732305973679107,20771713114740269276732305977873412,20771713114740269276732305976038405,170161873835964377239420766274754581511,170161873835952287095780904444948517896,170161873835952285914991050573113463817,170161873835952285914991109950769271818,170161873835959541536142307758055625739,170161873974620915194301044838505387020,170161874014234996451433213635277493261,170161873835952285914991079164443235342,170161873835952285914991050575261209615,170161873835952285914991050576335082512,30255578934535570723857,34682797512225863111698,4863988760683451413,4863953572553266200,2535609505025368238264511075355,32470161148247404024861,3723869934872273547237672064031,295011403236843491831714848,2416677798529620899475105158178,34683229879785960838179,424348016777308802272924708,295012731564574964215747621,1208828534888947464899827055204979557602343,170161873429854754094604749816259351595,24795342688717003559984,166173459780896683451945461498086233137,1733320387077744306186111587379,3733896767833694501869481628724,20771713109903975630405838683739192,3723878398533530386369204687929,3070237586602510439716138193978,170161873618044609656555229555246896188,2060145022143449308805405611069,30506962616218127946426125511300159,3819512132756706369,2416735833167861145145346495554,2525695107773648276458404779075,766340952314025492733464341278972273467418367177724997,2416739461273719756116578145350,2476144861072528324441068770376,34240472021809630516298,20771713114738203043224472764912715,20447046011897116604632826269275213,34240327906621554660431,93547479443381816050026457686829012762805219628112,252568979091332208805853838667313878105,455783925712684010339963994,85080734133505068915752721102109676636,37192960029468036306014,249913038346299138246847887147439756385,167502525477800362327216208234809529444,1393966070464160757223449219137780164039782,295011698492852656843920488,460619628919076135833965673,302259940045597691345867884,34683139858365310702702,2357271183311054189456251098226,2179007819572222628763344966771,3451292824869543969768366474513746049746785773382132206949191953552500,696973397598874853089400212353379520746613,696973397598874853089400212283006481110134,3723878398533872701730917553271,2047287610132882540518177891511839328277628,2416739461273719753907621893247,696978715322273227600782983254887592301697,89161681022840688581278618384733022614785442124933,27156778182317086839943,268409573888093161519682697,28558900523671824005096053687489674,3723878398533656513554834756747,2495977296375096620248313238669,35569592490168375710863,2476164203885642158507327034514,2525624985795799388758018593941,9220421119245622115292469123142331844787810728984415114396,170161873429852336242965520557909873821,308309292086678227889591454,2476109802223759500195002422431,11419370057884171856771174313160450634800108707,308312391481982578569745572,308312981921943310526551205,170161873429863219084333462012906837159,3723878398533314149815147074728,2773168248785530329362929947817,26714110365535969744043,2337456890013122228009368130733,162184964348604980624268238839980659888,264782796933714012697236658,303476393019605481078002867,308303831273901288814613684,34978161647371867460789,11419370057884171856746992254903212904697468089,268409573888093162857796794,295012731564508993519981755,424343588729932424191022269,2456291877425353621063954339006,2179001772729533281170834887871,170161874004348403459808017679352861888,411048357058066173695497410,169497016617535866885980766130150708420,766340951243426363738847313500092940033503353825858761,34481304688683962324103683634533578,218840368692951995351569612,3486308759976618446889656784077,37783526057995620291790,309513495017335260598801615,101209117905,309522645611320888891643091,2535573237251068093547833758933,2535573237251068093545686013142,28883389355891336869634975298884823,2047364697973484414159784232609026472023257,4288335526114975498046181872858,2179022327420179975438831588573,25151386309447765522154606459917534,28883389355890008650011861386040544,24015403004543045831202720606360803,13203092067130057774983161646336515643766772967,3723878398533656513547049145576,2535534551182082505855598105833,24015571418791378763220315990955243,2535534551182082510253644616940,24339961177118137820708011818652910,2535592584786602458074896569583,304682365432396758633714928,3763492480381300674281539540211,29856974723800044570495395517994228,244588337056218253522065024974053741813,299846662153940440689710326,392916535835196397548016887,36601709328421623698681,20771713118369408225062402986448123,37783490024808610927869,122302606976214152304122268360259015935,309522350535433726526887168,24015571433298488526527276933223682,3723985993964926174641591162116,2337458098201018016701543388421,11419370050571308261743170127235416961032623368,357857391305911442713318666,3724005349912121789189585638668,1393966071924682438543997475440593047786769,3733781917667456045622029194514,2030447759089666167742744630547,170161873826062065260463317185869321493,1393966070139671912918367813547286002341143,5397395639021407137048467986849182812005930265,295011108088942715088803098,2535609509748491449034037269788,11419370061206673988301509822958322922572092701,37045314008291889779999,29856974723800044570495395249558817,2535592584787124932802786137378,2416724951802412882353000191267,3763604910925408868345193043236,75529227005228871135702049142757231277619619600500240580482342,93547479497844276344389997751727491155770782979367,2297893588806168727225953850664,309522645467177112707241257,20365995605281247586097345128961326,275662538654002191240336688,11419370038607120375764918340030922224411219251,170161873429870470130259759787279521078,20771713114738203043162899576886585,34831632655242214118715,19311062657428357257328349210711356,35126023839124121130303,32764840562511371801921,25962752021863400093072131648689474,170161873964719814354772488228824094019,309522645611320887280112964,295009337021220286030320965,2179001774795568621825156584774,29518339723916216669511,20447154954256206821151155791467850,766340952403212141303851681507813666273422465752831314,19797899952564673418709661704131924,309522645467170511610942805,309522645467163914541176150,516713542176878468666013457419403722997683510306693115406431950173,696981374102832883206426034821534257517918,3109856503562993133419739551071,28042438110221288936805,3549179592655148391,11419370057883928557015418615892208288515167595,27156489905753658496366,1361287663909043520254777381361671472125296,696978715159984189434856885181354175927667,227305653569578170133058932,227305653569584767202825589,2476166622032429292946103637367,93547479530518696269967453767367373201065745814907,309522645467177111901934972,1862070986719092325309359887742,14929656121781454110424799922886017,3733781917667420008022474757507,3763492480381156550297638573444,67797605706495997293460516603259196806,76513056135,1393966070707668528011290711791330223035784,30587141469531504705757496295855497,22067737067318784428360186361943434,251482546378121308857996683,2416720116099134423836301366668,79734543757,2535592586705766442870347634062,2357324384901914691888170341776,2535534551182082510254449923473,123626479682905264308842688850356737427,94766929300,2287990063768852693607158781334,20690514167402745472228194331530647,4209143638755366494642367698328,34481304692310739782954165007095193,28883300220580402643788181124978074,36602375944750834128284,309522645232919560387007902,454574999820996384031806880,3892234614885201898028365321634,2535573237251068093545686472099,2535573237251032038360120006052,273244834714925284021343653,309522645611314290210870694,10142373488557809100456557798528424,37634727000958949561770,80427868191265314913304215336900892079,1393966067137251299672010533291170829571504,766340952313981931937956958247435500629695435272033713,304682366206947704148235699,3763488853161210035830299432373,93547479514177831254708893264672445062612481414586,2535592580064145890017490769339,170161873796346669057057567848777586108,15416493386690639870343116580033984,11419370046584192360153332147119737057879201217,261155133526676654541411779,222466703393909317098968517,2535534551182010465858578978246,304676020545159103629891016,5620305079047159135321445132250311042361595340,20446580490829838453245576924599758,20771713129250625937223216587052500,11419370053896001160886402295352111546438456790,2416716488878863553430177355224,2535609505025548430636439999961,2535573237251068084750935561690,3070240004454149668973682398685,257528946742000473762338271,274454203490631046900323809,24339485792427016597706669793252835,696978714916545803743622939935099366970853,308304569143664240955299304,3525804365175551058874964514283,10142413177601617588666006243120623,80808416752,2822633862414487352197232596465,2822654423304230979103673423346,30506011840789780536712614946051571,30506011840789780536712617361970676,170161873895398799670840439386460362229,36602447894566155884024,295009779797257610433041914,309513494747086293048268283,577178715886279451109385750502753301632509,270830820106540948193809919]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 8981356467463785985590505871156612405606403911079085660184212747967831647445845199671463158741106129744686795659111843282352918837366067422439103737060762400405814103566254088351628748927508785012389559875405569973462432326937156580144995229883610589001668332056575730463521816598894957730964543425916245313839263023769067126880110065162913932248774737500928292319768648323794998364981898338890692438031727601722026450783604054743716341578886168886873090503551478392137666320139561950125440530609472083100107242783565657117032709877889821679207789474982013381991010659258330601960111721921090444617328182724433025637731435207707070785234297377881613409353995326056399953314858606064133561955468993602174580300184228988117686695926624126181119823274893898408060243895966090968896484804674497782865852915241438179987335026231072671252937141719344442078678673897300613527142896480746297042474276130436942545601370006029603405463905247054643035337529450905099987184690493261167304158195486481203409344271224588312876821729390286966938411808680224703983863460478572917388069233244401059871368911350615402033842207579918579850513533275996653598290822679003043281578238658498620654750811176443777125877565676155059690519362547749916840391058568746204923483065535436284600374776851716935620116992023092821903276036454713466511157888472235950366619990514110563976169936357443271779712380596201650962563549220430951302977911727310886805771415174337484205110294715614528198426589862915872543409261543840353487041126734013262970166398694957515037725735908446770325812438683223350373734360065274459944227950112065594229634497307438546391531082779139561744090675865785946801308594850209000865242728015064368364908065330046710425217901805563769769847306486529138389864886686804498244112535394924634737037168253214396600224036336012151483432433284068451596218790399562224432020882747765986281600823371848051471363955251609011544800883797937270770899394062459014085135182355948872336104041816682164624825379624040228769984567903440978072448173617355276955998836167232280497296332766907665412768304846350876934181893051553631984485254860209452106194859988282796509826787947403150944464548649844048129590668845847839329421984304816525722058954977791344404702316239145130609683878606293728297533856271278349365927988302491013932535949903361532773447450152888394443313775980695311038749629244325435679531981028167916103238551196118278315294899513198786407572589445186684619991450975242700717647842046863317802635773183832640282057761311077969925677931540461849998773113068547872560486012651833903863494121230363190733953035296007444475248456700099771648752397171473658423298901632691558206557304497015201364222254847802100621753401239416631359968927024608281387432140104130888171674466500338888008669092523343269978063040008799126565436299255210558061985549834023301684209395378440129873237028787135327525288279282756631175089317803416165905312838567639085216855846080840470557835649116181205022839178325319516791874757675358628284270098616905139964493080593730615530072139299471144414864220692927933511178015369297057941640361436239611708557711440493639505301917471830426427916384188571352444798439565166417464061425873712484580052462306493662096599652881495374857721658935826137124535931722774602365083173220149860964311479147498831467310214032266658233493591187041534175368259737261445813997480234980835758900438883009795121889842157372542796639673672484760180760505127234984754863141645043776808766583940393013328599751708288312384223874426562183822946796643042649455592211139967976996398631389744088568117172118803703805469404167392078512349821068658892215278089090635112748907521777674634885948212828269128301066176991216384656994974961252360047174291627763917508513953997693901035491583841814656502096729367158740505208341520267089895004430177627338073400080072058494075254884029406499694467417560016372775871204898)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3773352469772257303688146195968,83086161844304760256977487909752542724,19797493857452180447155474391045640,276872497851704879334331913,15659902110184014156994529723324004,454574557099165003281635033,4288330689821401220373610239844,2387036148129485328603557599086,443686401555536114834610032,308309291618259886177228660,696981374102783336583550101968689448753013,229723357652873638582654843,32617194543530491058044,1393966072005901217100224002927446509590445,11419370058544647767684732321069375526920755123,170161873429840246541975458903635400629,305885979526585640750290870,170161873429840246541993473301604603831,295005647150023188899534777,2535609513438380704522493204410,309522645521213711166445501,2535609513438380717724418381758,2535609513881012525482542340036,1393966072005742732969901100665229364041669,411063852395152285389952966,11151712112846314364934975364545932863846324169,23041778062448813709110373809428426,23041728506159402168703226862933964,3819512132757788621,479958309151519384916858830,2535592584787124941598610724816,23041728536384761556596974963693521,2476169039441184532649277724627,302264220284781517201020884,1393966072005772453205940468048352857429974,2003805897119490486601946643012169627080665,2773083621764548016475554322395,302267762492004611255801820,285334093019179959473772509,26714002272539253151711,51428270716528078985113903903162646085350535936501353491339233,30830500685096632955841576960923618,36159653829664943249380,36159095574643086366696,295005647204103770776639465,166172485720110228386743467371007907820,1393966069165799272794140530711121197406190,284125314881608709078587375,24014927624686742370886763183380465,2337449635720280714297320445938,257528356446190115056556019,227304768017763046341253109,3723878398533872664338930374647,37783490022612004640762,67797524626382444011397843746247809020,3367337155682124784364033808382,1393966072005812076958604355338746123098111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 88431660875476677545038964238210731903464661659206999180342520346416135357807732090499873382580241529897486794447807026246519482541937040193005465807917537902024799846321117318859610733460124372492408910243957706701765032429010263902061475662475394303407912105449929073423260796785203504709912788716011230887856839119724157361794163169304445719055284864280250843292787166536083848989873045944867355397948266729181602574403623633109079630344543093258150725877742638805587800726145647373382707692068134030290393116532215334896793413512473161859528615582819736670804999647349718397577824733624922653465602869493774914006172654313294761739159065719485095185344021799161146539507921153028368944566472227984605764175710581366637644873094033372092960837077662211080480563499394870189434857167206010064385481955516581186204292759614605952539703062153162686028480126606940504431982650421395513761632734110365350565946816897141414908126891588837201759734069062781590141487811391515026559029737960610278034987500510895643531247336774660957994829891799759182297251120063872675911165188847864579289629082534174844036847036175324318814040874531876400630074495383095860412227234318471407557593965070898327686570259943176494136722398084772911220667551665291449311051689381525297758109286968081018613846434212893942186105456346401697553147112130424673560723414599596370616035405066365270963987191785605611198112241190690897403558584650253841803579809337168579036328451645992889687740132310083125769654815310490513208279061841955304190188996883481520490149921471908937958467605331195042768899387045716094769953338631115480112933022527862388410035220186704516216696187763556457066000962013666714271849653648411851227309064790296202733644840726648579104666065534104359305016675160603777934582458425408945110387614444522459659271745859848957776786665540944243592311746433240951489834705329126772865240636617630205152808896507078128763679170241363906339405351837525666945870128343293117177616804673752111693956739982896064025183351440658482402668485049388773277581738875657217062813150341899941358104708355348860049301008651049245959902301227829239176946054953516945581827380510290478307476597072127162994922248912404911585861862977201875758417156202182685374379564338467552069646985475913731176071927672544489329989616602044428541168036743356195139143223771451440852901597980408457817389131124668048387354740561061968372792901156056384554158486563956516504277710498590536121132169568774784801960564755905944808856372988145229574239448100032942761658138409603939722318214247301425430311813524119949431421165617779623732004637959492441652188830474705236801074927822772105230183165688361214282227240041478724201051787273306463786110186244062459403507367191599986701233153251955858126898812630761288802054670252412516355958384014487778634190001271314236963220611798860637970758433512400184569390039546552612516939416429827012173245690776376983261813086569004935587926982441346472092928111726167965908216876867998991872064326862707104872304537725107837792599410578)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [170161874024146982050610859021678778368,3070196483124643542324197758978,3723878398533818623342425708547,10142403270453787094221273487939588,696981374021653723560518189300762537138182,2416692306525116194132773705735,34978125583382422362120,5441882765296515899958352839230860486144038921,1911583752734730963988171495434,4549776740750834767195380836799654388824152075,2416692306082340262380816701452,33507511276721658901699567054592013,256315298033368850871621647,33059375901157869918225,33060384775652712028180,252571494337873805696006006368588175382,2535609513438380711118757664791,138849614075919092399696508278639774383776794351647,27894846130026611873825,2535573241531037015198573434914,30505982130228099259251362005555235,1388518230496991906639430156033233550907429,2525689059306924797475139557414,2297850062753611581562071128104,40641149253296855611444515388341057109246990179180520415847362124650256435,11419370049242648351724372819287399963533678645,11419370049242648351724375770820560923556550711,243021246520722781740603452,332930529548108685160417835452623722598058195192157842689916864690887393548354,308312391481989175639513155,2047364698541441415172483304642159219185733,4090301392622498481252409874507,3109856503120181183866148919425,208702913400802145814841123347255531650,2228525421439308221874971383939,83086161844304760256959469112122808540,3208861485036234814373688154334,34156845574283226997105035301394658,10385831803404314033131170755811563,8337122987065711436386981301919025555720156362678714112239,233348511491954676949621058,1911609144309572031850236909925,85080734004727865674042408792043952496,421300394004153913105130609323607859427125162288987235715322190222,12489468219446551586240681779738439122672032149,299842088370339622551820694,411053226980487224038824362,1393966071600005388663333841557271044954545,76513319348,23123185018779166221138430469642684,2060165573882382757501375748541,51428270752460192374369629051673487872452349351729170792356328,28272896440123999251153866123457074513182678363457550851163653015543093748,231611567637495801865477024142203725564298063645793739448011414702904192932351]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 73048521201332090823502727533680688412546202329921347136463607556508319462153191890047492735433677881652465490003507397270204855033624684509353909421540902794614989304103592130328839992037533760335535647967452368260130775711143083005601868659569681077534730138132498074328903439677795717574198386790439329813250832811927276755542137485780939633000260144688986557994131835329973243739627193860366536334647907574408942042492587884179283376148363801154710358039400037166082858796629609354535111168178129882940015400373577591688416632994272282220781579501490274252755952562045920997403859619246008023018567564705606524854020706044117443048938004386190198524075772932331637392313437868871955825357284519703315992582038649451155681215894927401734244520863688883749373152240104230464725101613990213227079919883474559535755630747036036481877601454105108082621656546968716317179634629672072432610199549026446719880380996115770226399487673848645906269789763654425004264873997295405005720726325241631902514646393561980637808418744416973765289949094816999399004161749293447414565927708870762823473966175562973952007155235607257594226191726578543220215730820337685669373236196511281733284203520101879764484607045467427068808263710074804896212059378094261439894800712720459951503843455254784706938381366975151170409785656456248333746602733755122763623336915523164509869504872217743392898728853681453533609435091822114084649036345420192834321445210314551750932352278930568986379751131137365508782390100523358498016415780667200986397365425410443411005778368930356934336942794323780189167314744134975157879877024851351246173239035022774377908376305673965085337806507106350500342168279652290813884438199479306915700564122498253748398572904907695354863169841065959448841218187638078309244714768646838537151331193993084709071092217026128262597354314763914320057509594967443072032601121389212126298043415824763237273966840971186500775024897477225412364974071377608224531316292242020570323669923383872179619420851610358373414947360334341411368663642026982104649337617960281930665322533408054133108180175264023916629579068777573876375984416578169690043867544853637894533995303363338621139886066352194346644290869832146099976796919687524295409149717488870516332808749582172363876141046071628744808755594505156110706461004585873721902450775512983874380897125444664914852549934405523203036450666038136452525318799384340696709103927868339330328718873584433646499862845846964579992333033944558015547636433477885975024896536892762854983929298144995026674079995140953117040824711580540125075075823733947434127119646584210974800112170360541091015992364999951306473151979460857219448753399991638660800157102208112327236535349736219612637185987372439232695555845167396909526094242582782912687780411868826267929162142836094692823428834513580373842434618626597897882558977946256875493625275510666383020684470716595244710545001648958319321376060321089900995897656509417655380)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6277865082087425826949417608846861311374500643637337823783,421300394004153913105130609323607859427125162288987251123517365102,249922448552426884191353136115234937714,22717170333585490806856248589949811,34156845574283226654767691946826613,85080734133492976262689068722957359992,3451292819645989862169686738178752221183338184853218781391486003747823,706005223651812398956708880546215695774521442634321140093985332213,124241020251881724878482384709882280823702773996537,128285755758018716496214826424032173052,34805813319476309814635624502434814,4050606306988727157689206053887]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 5686122438217375233018254938626522923230523741612128575856072543304044114584605904862584032630040350593855634850832610496301501559547298018524601847129580319917953310275809168604335571202281508265516551310399115430701681218540154854997598496621270688010739770389537882821625490195688047885489397197466008335074113284310026535985577903953454714260606960659490641256137097506265816056650894270420092124448993091031265558714522283420119336469313717150917926791385011566793032643469204560252652089225268587201484520317468569705514625447158760325647223129182076426131434308078565747474189979847875639860157712132800619794186244078784202602677259182813504604428525919702155689361990793444494774562979222826198351636313953096530849772674355670747237490177980554726218488668027227655926164938649186166882553659688230666715970690071082569639244211983034219268004873205055011244299635787608579560119431868402326213752588251502699959867063529854402655384938041676553320905912114504130915320325133760706090682596852305623821425494250124598654743480249293316364512289028315974552348942790075973147967650620581831895638680967245817419856694070181772638447688722368757939952630581962105363903682606287164398554958006195157648775366138662816304987122849623229955247368359556241146914412951079078812290313864127563710165699033046981403633703033412646352738600117835353560166827657423150030210295632518303120088312348766004672556488382732252703575406307533924265610680360469399008295716437110902741148543597262801534968937203619360518693905370218811890840395668562048130619790843499000345649009607234076750432007726811819490800306343159574576070543764010497832607016678339825185614147642707272503336015308626771778060839713900033217850687061337753315002345102923655620951994342696628154666172370807044782815027284950691915454216229610889362429715423777702525451863841118421042435910766995925977572677446023331766859338984434583829012474689930554871305846272888011057774329438485338265804180869923019936953840838764180212819917375854954273429650888298365099682983558293748846325822163534472942149202869310112727753449591649594185930811591481140532722084898748136226877709263591420827843528241245590416965337232304923529335848121919989432301181843959237413385411942024955383480041144436777833832850977164650054070386297974464113662162603642984893936675491258349728969233902995001769832356894506829301267904518988918141279182448060731747726686783020296210376908859671913201576807116925770670347605769825301376629606662115484686642404121535340445412665502767856440878218892274806814724534199951785598271410908374528157660607355157054997805204742718820541416978840287647319913179695079779154366347835557306508537387248676373150461007668907160793317380485865371142683273260567480)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [196735561181581219042491285537764318220,28272990844371180389640027763335131827626060427029574871251736545492606327,2535609505025548419637296733571,3723878398533818590357076352389,33797912333214169734535,1548274672244944307547710095209237917982266005556931397181686343891377025769248623350576782781,2823705916303715197918106829559283186494067218773997739815479023341289168157056507,16994322207354117953002046621954403848192499196,516712939771301232329383349881050712157747545319813021911755202047]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 242854192807701283910160408681111916545297497288187907153171831851693243961353833015826464251382210540051788905497785341574361240094450893265140698797609731874897293134115236478779780615891527293497059571594671069587264912357840754112154156863864497797113763344964823381216245131100908261969019690685077900468873034502682609587828887750265138658451864475321270337463416925629121692442202902842295960212369947562920026311446606415439775420558534717628753786294831019131199847274416086275201692782800392477217879857781222219191384700078005120884750974262126768141863412405151566577997298297968325819602051667527708988321462047477320125849204421589657368164885348550843086334555024972801065072641360167197413696150557667106040434001563927197400223408786164836277057750677908246568304054161694863646628357168663226792387973099332566827649772586730995700679373652422471652784734442964706978296258249747632308002249549041970367824237851260625217651722109456488474244541279695918731853580390768412274567401355309112164392227307584079636525406012322020044882948130524676096082954079449107336999659199259797079549817470124685239702776546492501272564317641634397731359057565143129218227470039881712182637879322420161541866430033457620605549395367459236025365577051112045546248084487702862817953552363749554577486933750823318743523925996388174999653837265416514205918064927696841547557845377995204150087477473046923369464943859357369577878112931426991116549738386183802767268262679073079714883548627781090404447938101458276049019244577676405588739411700072567913926771935706579269124822631799864349881806107415851396388080694968300901277897853052983116572337720945356081082736899599544169152376042330924253035203638454228327633371823862464545178539541821131402441674148118783620675789311992443987959293264857552356364249971723013172178483605633211036598028598624926982278975221017517811771052559329671295060332763745461667642633563273931294349975451499911639571522330416581074992404851173030879060956148112715966787053352040082200538858889829243196839942922152179109528210693658393828187712282331796230365292651260008728310779653117158741065277456512468035633814696076050946038878309489648395874718546321330173200876044644950473445825407915736286409938616120129699920761878756503884550260938778591873990923998518588858281230321165812482603681124695027457723252081125400838844677789399802683474704043573351681790499532735853980169956623096352927934161686988558773072793674216499797111007189213542064169575829171050223433622044986078311908009035811695028259989188133815465222103280847418970160959403206606314336723728870703121632395068005867994192283411390502841749766174037474074889449837094351106589447386431848051451962981417224917202968277554069758156686848293748543480197505463172443940626264281335874676)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20771713103856247191045154747915907,2535534551182010439466004029080,421300394004153913105130609323607859427125162288987235714784993157,37192869922289237237639,2060165573882382757501375618952,251485055405562098671296393,28272990844371180389583153426716915546264126480384250284501271312487292927]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1076002176456457779871550159433909364955978466589783029892535549062571279853904708012037253139472873383184998372348498051281276290721743770743526570204115123141715235522292799072505203648812378283641089300848271394122711519678325640748930402243284035723924099642446905676958504871197476145432464540843087238361233885549792278084561096957173140664708781969542767792612149763215609391387682225491157216993631827599981993387233770665989393438566574502424003831663486098916309580859748790945176855438398241354705675922404706340675134709253629744331987096626743610662392061060518749271435970647202726555707250316883452692244821820612363653392058929409944060565966143988989415527950150502817602945901989390103422709935755639006036651407050368773890732009595678471637269367188916844670602991991465045206958151782515896757198556933528742591851400341905240861203879186328274972649762259794873585725764747429920926575208785400436897885426727492766384365214485097444205202605728171073546065904817821455837616978572791886187981144183805477013064125767443828904869641500335379608892004179463920749416462442487423160374889882584850969671980505990400941475592372518236502517811963337417405700820605275466280052940947329123284200042209153071179474581992477694966716759035008403846441790695489400481531519164752496390279535580039295574389027847425682580480936209802173112286692001647075970136173639568716373052006441706414976544489381330771936441653776306210561709994173289726618970086574995669361267265943823269679503384554947046469689106803707795861883868243128306918019663122570869048873192768699203057199431673991905961865951111273238783141027746590588378883639762342175628458034661030038764497765583705679414613616134097961676022087856210019973288961124632561135674946141851912734399693538162961675274235957093574765155008260265325419324720757875153382287618447574653249696243219625368769319493424188553694414953693183716144014944858874657420404098134687927607891568738392020596037711190521103953285253039149413487080331512094112799839876890972470956054930282911195729245770819068285488979055122992388667150687461454372139830805985794270964509656166894759869378275035100837268412070665711949910441515393803420160405174406984045712720631485199832441525643968546458316522724643669889835074672193005483231247784864850126233165802092377081973540219259499580511757484508223879272029781453812563558289747441336640947411744336537503305453949444867683786313333966827689518269421450407586651830725812831239335680573438854875582131670828262608077822657575669174333471614484920134606108612155043640002216821492035135274752658884158149642843404999047737422844887023466522094564745346936808314121325961984279999065203864983571347324501593155680765258668991871066082357332244107704727885315826270868)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51428270752460194470841138833448225027725239537229887172222980,3644784427818549221708359278597,1393966067137439482274903244036435548184585,134469570004486327000624492287584009169994398310431,33797822254624552362024,276871759909884328860098601,295005647150023189973278769,51428270752460194470841138833448225027724648773016564348100736,625363248862177752031207093051114491096197287082891502167722696844,299847400960540079474614419,37634727000954654072984,362693684952237913229598874,3367464096582533135183515361435,299840317068524611945898140,304676020346983128644853918,227305210955804590183981215,227305210955804592599900320,37191897052389272592546,1911606725867474862646596968612,247857539806734889492553894,1393966069490317860304704050208511476900007,227305210955813386277003432,37192960029470452228267,35422018535405181608109,78432889818080562102233055728447398064,2535573240645683378262211829937,24420932359207715757531639950385330,680645826161727554313344410589044968661172,3549205980934086837,3927605124642087094,20771713113533114578735933543915704,170161873905299899771580390967609270457,33649959941898096779450,170161873429863216575342067618209734845,37635411574486292734142,170161874024142145166740779787565277375,31436639006588096061634,170161873707195640906639164364403777732,309522645467177113512550597,170161873429840246541813318321933787334,27156868263103848161479,459410703171512495842435272,308303831273890294772244681,276876482798848542256013514,454574999820961199659196619,309513495017311066246389964,295004614078322860752019661,264782501767774642820325582,2535607091896852204378498441423,257532193801309606060925137,309522645611327484350406867,233347625940143951204360404,308311652801468337530282201,243019918301084286475346143,251485055405562098671165664,411053227052551430178742499,2456363213789078203247221776612,1238086335987392001253194375397,2931588307957733810748174934246,3525804362961725590651708678375,1393966071518915375209283218524060166332648,2486073775323033812326495166697,2268179400643084937144448983274,4209143639198070324804252410091,3525793483957514632296224039148,1881896165367509749794790809837,2535609511962082675093035524334,3723869935610413561351290265839,6277865080625745783665567401404211172175450381025193730288,3367348035571725408464978878705,1393966070464190472622604103916918672367858,3723874771756359772857562865907,3763488853161210071018967539956,19797890003100454939208970683392245,19797969280835568923860868998013174,10142403270453049909069244167626999,93547479481516041591457703081563170697987680051448,15091123008167146522075523541246201,93547479497819683597939775663596499908240576749823,85080409535713575534448336886492700928,83086567492511346599498405828904493313,166172891338591740477356867314714222850,85080409565416877166995646704291881219,166172810535768285987940306368754327812,85080409565427757499354152972433268997,70456386216586847059251190246918004998,80427462463830570631743914838069911815,169496854308714830139764693340192055560,225987908146235002309253588375153844489,252580904514281318110729845164036497674,2052663664323876836022251746954880496640267,1023691663359497750948041213714282748485900,1017711554404873293105251045721857102048736365873602832,63075383566513484944581720876392056029989186905497731722256657,4961077789709088819756410569849516814822457746616255908024007530782994,305892915610443749014708499,1393966067137498904606747887663178332709141,37339633152170874708248,2773168248785530329362929557785,766340952447851747310121979792047954000167245323149597,19797493857452180447151076344537377,226095842306254599969644834,170161874024142145166740779787568914727,766340952046372989554534626869215632763791891446833448,93547479546856898610176351153230128354706256011563,2139417916241367092773257388333,11419370061872342770485035327435853339359682863,2347418440094894324720991674672,305886274782577214113620273,766340952224544808957953738425614126503577456710754611,147561995675193789679855651365461631284,2535609513881102575485661978933,31584104815608889844022,18012899311112706976300097765581112,32174472685761461985593,11419370043258525905308019893078443883831533898,2060180080992452322434877006156,281713808976379604833345870,6277865069662208789553279259295223776683145665270167773522,11419370049242080157011065807489431308857680212,93547479378040290603840541631584515255181445833047,229723652998932800272769368,284121477454383237738668378,24340129601038615233457584094716252,85080734133499024582000645545273893214,10142403264408420504685349713518947,3773395998924552176819246735716,170161873786445566151818072696872444261,766340952224686370410276796556200919542989793783423335,20771713137714729789845719619117417,430393531643407235837731180,19797890041790804217986280237179247,308312981921837736203886960,3733781915305984529824146792817,299839283726515937513873779,11419370050572606474620387156224858023229628789,11419370049242080157013482035761134489607741815,2337464144601003531920529039736,5709649635919088655512741982900857830319366522,1065605694123323202886403400936096342299163153603371390,2505856635073736145526967804292,2416716486369800167415628996997,2535534550739288608085522751878,1822466577016127052733388956039,2525695107773648283055474549128,1393966068760151103692616444563758878433674,1393966072005742732972853192241773498737036,680641838234351290371258073467804696748429,2535609505025620470633996001678,1842265156787323341012868407695,2505823989943959364494886543761,170161873964724651534529126756877574546,1393966072005802158931327612708609862902166,170161874024138517208239906841384886680,265992165457110434103042458,285340734711847580704874907,308309291618191715114623390,299849025319003227543576991,24421288964529243791253746905588135,93547479476062216447127451582263525133832837013930,170161873905246702312826603042083742133,308308849382854663074554294,2535573241530982873046192791991,3763488851832612035582506213821,309522645611292308568744382,1393966071599688448204292989714551957889474,3451292827682028715467966551125062670599145265077173356927814511337983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 50553438647777018322031225887993832820738039447523434780003127214603144721441278283868515034593607730991802876108635463718341581913089695202334950006924821841901971833797576561529535763963322312592787932151501227046532362551509304480599040129088041699431011560998360707743547268764811851992635795967906036929668463043420345806001353029143221547912558289857754016586297644574946644003283138623588025859896195977326920976009983751957855035868868844645943822106779535702302613789548780720704064635715062997357283200070534459566044809551367961743201559215350026652855377687593664324396952902175918566513661319478101817095037139477763160762799923678972658206537296316679880056843639363148009457906231290854799010677193816545363462947542378834168318255377852484314166605495596036421945148534599361943177553110385613565439108564526631122611978150170188527872857746344308776256676021415138223000605797894669527992274065094224398443036281032472523424222907616201381495247881111988178340267557518447849017499776996728422390372001879056932124958485239319268750186086911295969294466849540584528503611428446372713626313144876401055948112667315315307056839243278618232701640220736049574707234559181086123170903925611673924218088184896541999622939644890455897382009997932817124416797037158700660534371985788110594347023888053974100008925836112440080794606655221964685844962438766685446155977661967565484706562931045687140861608003702880468592031502713313031867799053160323672709660352949820155205709225930132832728185814193267321930481303823369016649877577241280297825357045423286795601162496057777234388863541638540173718894478004107873921662741855550749856423547595995200167370794567288610818211887613882891831121405744267394141396213240559652641189315429442832851804233987738343760144245800812050904760358670669335926320939963046477489940866517741123854372354993139172899909392247471175785663617995051360506081482599389567343490678326468253192339136339641720488640331089913299516952318801248219921730091552056268208121265822207133661128567442109895777603972775043042810157528856603175083929428035523777581479243624745754880559229433605640928130533748163115889841983379743003420063104421258779375821709983414496139402274222718263898091281573249951822083565128642372080617183485691110584354185219225649937689373385419825899589270090159228018979556743375148410574860532613029996124504148670041903134151788255176626076362360821086323082416792727721553229661742381332746936995173974899356077641673392058432376301989505878346015087411918463132483563917008565677924255088701781699280311235798339108842648616941114536002473668773838666569787884785097337389078487025388987256842983810326716736207384504868927865639025662646441414564672154857032630284693590769376268106636151743564001333587485429713517386676019759396104804490228145319486658540451112682545066459460624679169871852770342833050198394261566611602937193912737834788847893643549266633595590122099674905439950973858561606094127699003465038958451418718514942931871872658278520645200516969680042640110596300637287090639068864394021744570662492756043399953928394541892542979723794138514580480172022110907460464081162564523471418775720773953013362791453172849321149990859137199309316443740975609634970372510344007929032080596150419846282749148541347279140565379055627260796095965617314287019339464308575705889708942824358292767867711866895336294630274700502795225512525720511204504023385704639264967578550757418733631260263023514947815037)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [766340952224544805634883748950026260048128511714238994,309522350535486500937540116,309522350535400735809118742,3763492480381246611295070233111,3763488851832612105955277447704,227304768017760847318000153,276871169560024181851693594,696978715322243524299593896481140519772701,309522350283243135798518302,305885389230764286928855584,295005647258153567937765921,1393966071032216786186031189627937947132451,309522645737434879845343780,15254194488524990819308924599706152,170161874024142143542976897357926212138,32322569069099636367918,249913038346299138246847882733287088687,51227280879304422526163866304522252110886797261282081969316403,299847253152301344269574708,99061899829,93547479399832319792339759948741813968933514879542,170161874024138517208239880452566950455,3080120554292272171703679066680,2535609513438380717723344642617,2535592584787088904016773521978,227305653569578170133160507,1393966072005742741436514881499044812825149,423142632894712304760726078,24502240263407307255064124298732096,33650122190237037896258,170161874024159069980389230427203838534,275666523384999464892768846,766340952447862637679229393916854755099464546982437458,2416692307115412004494701109843,1911606725424771032469948113547,766340952447851736676297993698425163576042177437606553,2535573237251068093547028456090,257529684737870812538512027,2535534550739288608089818243741,20771713065166045720436193664279229,2416716485631804297076852040382,2030448969196167534465169662656,2030447760270347919835995939524,233350430349677100989063877,2535607095586705494845100040902,93547479546858231975813409402354510562631527277255,51428270575842103740265697580428495923024229796520158260732643,11419370058544647827117945531071120469251171103,1911609144309427916661892883235,1393966067137439470185202289985984760488745,1393966072005742732971525026639878570746666,2535534551182082512453205140267,2535534550886718432292983776044,2693894148418015977794882085750,584375406506030095911927260113,33058817384418149508065,30830500685095895032000235791360994,93547479519628992344438898994975652610130795930595,170161874024159068947173329148534170604,766340952447851713414402359849202468652686470266856431,85080734133479678078673314406352659451,766340952224719037517582435335609337069168945394983933,2535534550886718397107803235326,618761141823349313953741025863218681725788370848485734431513224191]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2093869252415296388650404920033252905763247696093024731519172213071258987317698621232784922503043970284122476956261082680386503289478713054053121735349960825703748092752573871903115423769995505133777341970901580440411553248981659761573725700994294615790351025655621076968995325081299246814542145030715586095284399957541970170339517417103088430813137643417035924851033616730550711653335646729524683616369313004367260598370283057987050893310160053067480015416343421999392641248099336496533324895585748271575547890875234524591125614988873421107237861592423243640978441347922299176854166663572548715520200495541603066959724205349135542483857593275681548421903667058844084610621643843887597922369386420125968085973371303366018680105578355056176050787519502760490561948480576830237783694928141458021233157203187984208788781919013656459269765642882682368211269450586698352254094566219607666981867338204996284113534330233950664902902090023161039911264597181485205247825018552125534753310556483019924012638721673898714102574903282362305701815572159095103850808121560108142849129094365421025814277349038954498014236168414654515389489385925928419473880282309119679869454929076381632338904010951778016359507700895022914178177509128377596747346640352930575674678609445604239827281545027941021326951041748610009996306228873246029526021568477782214615851661934170700821830287429959186994536042221825587036693399839477906566557769984735794698191441644536001683668980814177180241356532649169055540451536482945124761233065313737934165629642568086928658339068051508175512175167015707995539838724313833254318004910599321358849373817567816209141239871239064765675450788202725878716658086322629922234778987551877366119027450277915471428512284013547465213915317944163462419703219211230304775888498485306445998649962480609239198198256414314478669631266652335363788256961035458695603649852408424056526931576922493663131413914249965844334391594103391955153858292490684140254552225523850454004776408921105853791181016778934178744163124501609382208907554824121175924468960062782444609009011074283193070087836798072388518278934606184066612221928488875715793229835469999194862044998768849052672597671463024416727625393343488209395568561063882143318382348979534036167014048638247153203907193994111121690312257041377014220175908434145894000658935478377648920033023437045721380930130868237594070960653894470870492657768872454208338665084279570698584300879767660351664730537752716170825358574805844982484410854227363233538379384769457333256909803907510417833825780132694359526378394034698310721994021425590406005908434209312006866209445333097250127999869379603644519657627476686640393671343461387484372328962852567664756930769425120555387143251864131087095332066944567699483247461902515632388232223456887813656098194158917897312890944543581734513993757410171038122270364170751530445788436191855366379123900797591221678852088704559404657212780156152560604297464399180934313871467038932983818648534424207946743678481674260577922844827281048195822061689675179922535394321870825201475581)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309522645521213707139392585,3763492480380958365525756191830,11419370058544647777600343959655909473286202455,3763488853161210035821708485720,309522350535444721643168857,309522350535468915193947226,2535607087174017274570175194203,170161873994436420959737382492586353759,2535534551181866324278196872294,2535534551181866324276317561959,257528946742000471879361654,1911609144309518004047871517816,2535534551182082512453204747385,170161873905246702903356607178482754707,2535534551182082523448321287316,1393966067137439478648568507026123233010837,11419370058544647827119155637482355815837181113,5709671410667825758239147532401347876587185338,11419370055886191845455262057777258320363889956,493702795467117265994218448872142859888449530083581746104469136687,459410260377623521054336305,766340952224800705285643460549908795387035433478497599,309522350427345129734841665,766340952447851713413915572088589290063270314869368217,137392573202903614592873632869205956950046137492919,6277865080623471080428739996574524617485439444891830953435,1546371358853645568681138639150946642666974,57052578436272220624954753271601803691151891155104769409132012,33132211198321834127836183599202630656275546568122933408927893039509513726,1546371358853447419690099856760600697087487]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1116047931988636756602439661523493496466946278963190282493131986716144503515205170484605375236740246517133065901643527699868829296651414924358708877570040014133458941825603430300049482672627244605060262365818582915771968997041319580227552571629842497056198900811059587674126666720393457687120436530496392148889008050062072829220244124553964656974105961745175511292156734781333929564229510740472530426180585451780889988269429820619787526887122099681266481718580718112801196646321424750434859125073772142330794244487251495332661219072252727261064572285025183408184995352937279340026593081053408002410155693949827513351351574542238712029660269381831260808090680377514574218144847833931911576227493301870409157560079595813864266617027260758132226119243021140919362661741781123546879220335006134010951878736234714823886845813146671568827736484966014935578930637294878347863335226970202870152559367678068159133712266880465614813375251289753728910560496923725445585509551364743050885592185877404866948298418593823250391735447730558843020116566991447311887440882701324547822506867237042196008539362689843058161145395918090531560255226119890851954712099917560944750982239024953427943952586136768483610812895613438312400045907028606404885862594804727129989920689783939865636883660263857305403711199178910378161964176728909725505983559553876186599388591193233268241260183652982187409307681911014541290857924718546322863884327531407322034482144440836264691004364870093184216535631024666295969701127320305637322314060693953284398203257416348414447784765352951892119450734056708788636709836663813058858638178955196062147545925576613629001480174069884855938353412155258057343819112184084377496823317761511636391602010143182651720714660586483500033970585716912557878854692495751851438100794040549894229280002974943839171657630940422820731252243547638203958675323576343617736045990136820733734983984528934136297423411193531758601977880619603341645074448347700161550315072038610666153355905662769521553309883249905371214459109213058159083861858087471335000296975789790383148770618574209251632305157588129967243940589585214852852352550478624852306096949467539151790184017542149144993285594851500102463601465432342239976912071841663871387030227591879916341863907550343617832110338815959592352879439630184543316380924596696247933723108644162937451292601620722326338653018891323332671692789507632034770761032031673034732102284851107309276144914093548346686989864805187723431326480520190774108901737827834338352163201033052455961513989873655552123256385558138875990151150863464034333238372016087471032390735498411554279418368969546711888217218074570511612823419702822062945013098362212320904317091958784010704797283188694675479472147379492903537713616632811067433785597318431077533922975975996263362908550008598252636250693392808131590211507164238689306846501164064810698429974459588146030805547800124790427876)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10142403199118751949583155377514045,276871169560024183193871995,1393966067137528616375288282733710483662729,1393966071599688449414104234959934488684455,117300399104480930677981325832153595755124941597864948477945438211954457520955032269154427160762722228,309522350283199155333408693,1393966072005901217100224002927446509660088,170161873865676147107891305137440663481,229721881895328937474762682,28558900518836120726630940724340668,2179001772729515266772325410749,94767458238,1393966071924613099395130380596630767151040,2060145020667439529546261637057,17850382531872038398223483368843204,15254214295566357273172850643904453,1792746345847420716211414247366,1393966067137439483484271785504434903263176,4090275999424091667344141690826,93547479546836961082695311746121406489080038762445,275668145617477685215930318,29856974723799454220641849069545424,3723878398533872686337485449170,3070237586159788581946303752147,1916655063575693999298098441904903649044438,3109815400085126236027799644120,45749042318667342391258,28272990837778113039052260871278001143276291394644529822414572233513183197,34683914569881133918174,19148912316906225125729595191338977,295010370147117773816506339,473917517606792294112372708,4209143639198070324807473801189,19797969284462789789188843414661094,1393966072005881397974469761777608563632103,1393966072005881397974469401414871046432745,3525783811222792113366019254250,28883349732136901950712539292805099,2535609505025620477231066163180,696978715322243524299593896481138640725997,1393966070464140919957313619090076871567344,658865096222756303902835075922134176147441,766340949771435597913177689588201281451592856249706482,28042221911050895468532,270831999671195797579245557,85080409565427757056632295203404031990,766340951867967024643787648883692483358625680727615479,1393966072005881397975060201703155345139705,1053693001592214114723003118424188656170291891857303551]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 33720820811778010571340581284455527351825448447741852488853200489978831586577132541479465755302797380884078686187122594109422304034662627245591540283093832276961913471768645795581474980733186449092530021047518853553053879676040588484244816289008743711449410559675300597599617156100376053673798342673246514833309256835983010998472805276273840687860848667323698647769223711186890723964525187780413413168510611125140078842004128854157806274578670108599049749554690260238275233566135837082698500756230710253776519137621664517582082498166404064919496904630400399068857795670328599388802863399387275811975745144110679145253932625297503904660641150670498801789931822054519354421604511097370565368065053695131642507514685580960576063389174335460758245282739339962649434213040332318466724931441881100020104415253391377941785401290515130557389399651264712558912772495546175216046241930223261892464343475144728061501630138444295586715586275995201386951082417510142920577519180417053849213417471077799017129883503104133720702507654890521962727438420059978036350694895876425275828958127017980066146858314245079789657203335444376062291991326042294064059695957132354170849816497168989315527713379358733489693905120809087577896598547251547789930792649615256752896459722969020656115397581472158925199339858048894298954077393883235686123167624906850176816182486571754001141139487767356297866313598875053358627086763443625686059683809737579293878399063908845584829841230196975185411033359202676054048523132337865659145332556516374510034257920793747088255103575372483550447518732323845853132040193080559844047775011422496228239822022330878527949498559211978477971052522561360010036443787318976698445141789316552296211341291233178335847094413976999599313427143886434151151652719343146840421850749491828939768818486368289945027230740070471122036696542131511550325002930786519660649740656301053841888654134407055374236106805956939720797581649911145641737332916731827342534417228306145620332784959227636472601308978053970714743175568453604765664691899350676147970149834710548943362553846699854118215882853911995656237456396708353364101906390226071161638696417843535546105152623581899854170948141298081455772266959152409173081503929333140560461020305795812876617745276110162465111127191771598383246738996046482488573541094829490367771977383778926341947525889405258898821177897214719494033772550588514485912346749419512890601586777069813683726225362312021958311080290662369792313511140903383104340876877243194154881328472097298732426475999677427275426597127250823259742096391631828510101396537321722405103760807585625626774982938038943478270048197049251637242333946273747545258454310356894588028993389897373984269338485348113504334663951073197259764487117379713509800198700205475116423638031619655314865877203018781483640673697742316851459921409250358223820236443044512931915575728103581086559253336043710720810039289305672795987759457168711684662367768224378100603803405977)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [128624633983424574551147841604515216811064440694784,12489626120434094049226986790827559074382260226,170161874024146981902586509090165336067,22717170368644487329777069427566596,3451292826877211064337434188388425215154514708996291717115327906195461,9637098301916933686162920990311581012962938274153909856262,9833257731147767460032789409786820588466136881793410934791,9931337445763184346967723619524440376217736185613161474056,10004897231724747012168924276827655224558716183828189915145,9710658087878496351364121647614795861303918272368938297354,9833257731147767460032789409786820595993417402143626471435,9637098301916933686162920990311581020490218794504125392908,10029417160378601233902657829262060163969335489432912013325,9735178016532350573097855200049200800714537577973660395534,78947109289303520757046648752632590570564485951848400185894928,3451292826877211064337434188388427873935024837322167529971121186285585,3451292826877211064337434188459211258958332293854368079673183111882771,12283033731446589935869262249802457625609350880770226761744869380790122014961394147385862235760660,3451292826877211064337434188388427874908699352633872260606331675944981,20642754348195377075969397144863591499960979270815183729539387283967983191032246446102,21614088794308241611429128098275359935306182614293563198754777892664114638895808915480,189004444547012409399902724028425880796120503525656756593085943355147740009996757875435546,295009779797226828402894876,1393966072005881397974469401414861111306274,19797493857452180357076884233922600,302266581756288501005002793,295006385145924310243321901,1747912155158533613055666175963783200906588757006301708190820028179810615098036289263286560815,183777976978065778931410992,11419370049240051609008926210870004526873061425,1285026526745352764367139456659619329648692,2337464143567985852795798988853,299840317266700586930939959,421300393709842916356419478621909646743036777882395915314369013825,24015492194255641885658020816922690,295005647258153567938291779,218841106670827722264291397,19797543379889455050746396897716294,10385792183279755500077183667578951,2337458098053444064108645361736,2208736510122649265711853348938,28272990837778113039052260871277979362545784327720851442448571191930333260,85080409535683346190833958988933277773,24015492194255642137883793501071438,309522645737417277189826640,227304768017763045266860113,2337458098201018016698321774674,1393966067137508825053351756840291893651539,1916702915783829464412121803398435084118101,156867889700095795934810904442861430871,30505942512520507732433790361708632,7969743153454846608269039424772044621185750109218150688863,4248764971648666695385163507808,28272990841080171176861030016082550550217602035103275906519773259283277927,229719372543494804548069485,164844068971187020420266974388265166959,664292329748109851069134687919590429304944,642511599809138600658772494793726065518705,1916573981966332368590336626974013667453042,31732093114755835897971,411052931922660649335400565,1393966070383100413222731327460101868169334,28558900518836120564490359022725240,2337511298758338400455819176057,162184315222353895374032518914072782970,2535609509748563508813944891516,231612340943078302015916121057509385425612399320929921499939472768306354792573,2535592584787124941610959251582,3070215825937757376390993782916,274490611761449387114373338842778413193,2519867474144943490718920549910107480711024361509469698512661325623355035349100684,2456363207295680167516313987214,85080734143412214383964900943617304720,2535609505025350245860261013651,93547479454287468764373329055022023441197469739156,9456463421952029542809639662380234329430763670,170161873835954702142956513378326685847,309522645611279106643568792,37192671561571064391839,37193104116044648720545,93547479519631654614088041470334988557776313264294,766340951867890780788129307040466539830186096468699309,30506962635560498338391420107008175,196734181413226303888985465938520877234,13203092067129895357250007404642607260125407415,93547479519597754999750215837230581125190472411324,93547479519597754999750209790534961300641094019261,30506408019080085374194198504024255,30587141479201287606885084151326914,93547479454263540064072961319709259589908271179999,2525631030572381333703854172384,1911609144309517997453217900769,2179031998088632935745348806884,6277865081356139790407842613924701843304873367755143981288,257528946742000473761556713,85080734143412216745436372754591623414,10385831803401509659648809564416249,83086648750906405033273772788488644860,6277865080625567611821570424546049750475000597623489669471,93547479220145948795945989247032820439371507083622,51428270752440096503881544923810560262111434196585512275159424,28272990824622714142210680293306181458603445496545369062483739514409724339,15543241089074538637572600113638274991244881288282744480105992436517796704473041381847,167501795152571702976023689922867505624,766340952224822514598365777480258223315837179499882969,6917765270206947785505247824935257159908890744188375048339063972231733001018026505846676144242126703676303850,51428270740486111556319743580580733634212976547974628477708779,1137467731950460685727643841716243400067531136562276846,421300393906038263451759943821220782569370671378694152844278999549,11374741337586272405573485579444571324984404479]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 26436787814438159366707391741375328402549904919799182657338523120002299708896296834455685578082511117890781502549703648899222578300990804792195802387140706179694919865470875419797718949715258502062292081943284986338901259020511763258930144254494162134197889993863933444489294582166534285374426562450363206947597457484626387552341814374898865099144026352100489563944408183280495967536075714938907778146728879536030905736538075068284818455199628645187198750058160690142698261454944786699449607149391547117883623435013482372005749535634879201079158509010555968931166830608266302205065550747482309123720206978661609613965276779584316489315979248059312211322041656432518374949850756190332553363206291861939667053453573289423286797121601419609205999662427203141077562810373033847860009689009124903356540966977247998500060982486667120189806351946389751971303360936922613105367710956322730852405245186825031665089805615784531460789707830726888041630975931731800702498344312472068789759424654535666528991599214866412416988110890096396626279363887462274696607337006369509533829378961809153069533859910421548206548119110484564954850297217054204719505972607300501463367062255300699830265839591863431948881651011045509144319699928472979241844408716234069721244423291499528558128559924607194672388447386479589542850639260501747424098108670165546098820743849122589481329208451085147313540811000351232486247112782557745548486231671634028760035591711034830546737875297177583897348445885463618009270651425068216861146996115357294370496292854645670113756401430433204231552807164142679877584186013811509188782292024846479692381591370607326010105203201337069471051868710909709926038021292866481263803693823695826329078932714858901572322427067725801530470312280631215495788713025025012296900552945969891398532978458393939112138975337805125314846419719425954197360079863768824796017436317783712051294455501000685160661652933459229628388247093539658730961454043867723805439770620073375621231985630183589622848775086331536726314862674194900881241141248258984108697577175140525007021666776693458928740078751183035441611657376706401293766015353849226306620348564318188218160680216448983947194665353363682426519645974357869975083682254741011446572643818751150886980659650570151291228080760225200703619649486051919912714446635795514901583653302061783963606456619828224937822087448507112421472908131507432614499834866898585833160333447116567473017091479196240758391591959774101764457573559839420479180276766554418339070179480368770943992014131497528491664937480494243949278054668444185516676221945535832933349538997124038346400970987873656663532533481992951675985317719561113367504989443381272707482950801119505534492824120292488383662590260512302897370413829107335159162756448880496116618271978551731337551807610522262506488645653444760031781700937352610513422995035199346217549056131517897665688248112639975004065846769392293078501657088107599327843972584825816280016042009007792570885500201501325972125275156712031733942129912026103099605242208343234945148974216400409249803992259936545569827392405017147521957066659878678036156464404845156765102877492458911301861287719557205479903808990773681348365608677278998527012829907629746204363888597624283124786186979486469328)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [295010370093037186571708929,28272990837787555124174358210478609942751785424963880568230186545845250823,421300393955114054335073083878793575617927257240593884922393635595,3763492480381300654490329721612,85080734133479678078655293410505566990,1372159415710601970433305181416219961764625,11419370058544647827117945531071162266263726866,1916611200999409928014089363216950677482306,1524613894542321079981247211881984634563417,1611744786583254487840369549120457042701147,13203282627913908372431391477318421614237035358,51428270740483186456513667675694856629569376591119722890373993,92084594800475860861097528087054210837456173280113,1219683670529232511342260603846581375904629,1393966070950968268046525286653776259689339,170161873796346669057417930587368532860,1043089252608896967217415847204289094173775506934919663706396308150786362058210823990689049579,15543241092695250618717310535750936577811499074787055500491372490019183235773294881785,340171952256602603482603564075581606105365991466999253492011699446687139146751]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 34729078239619428387086199903120121662675004196748998755310154694004161068775731663426873453588100638999222187083068243089930891423633539212043156551297196601490274585328956793148000980824162847583164311042776752584711947284844522143687545932242009393729409212522346520884008071272995204198321420260563548434560319441476049795923074730004911100954422129818249324690315608398058031750175788378814152598774901983653428125647218040854984532187974930619619271963342773957921610116767525928731316808123238903190867966356836004599207863964375613636033231299758433167923038993493911021504879894066969900088501711909500147103263922834543339016625959800647534388311095093375623097776220260037555445288220062354557353697961165254563369837011621474223353903718429881039266823784142739564482259906402405453253872737773822539888941398454528144800819869457891495795705754578492891026267964409411019198775716474416914020071929715553385737719012810438657240586088654172188203024110313519255190349955927462888617998007272056273200917480069558755721316459828836412369284203655984927267832924908815940607110839350964904010089349348659491618358700096305942045002712341635188004277856646617829777074008156142220768218370593439655087619406624265387105024610341179741461376601681231950296377177286680832883312390860583913136938902215355412041941944641531443866211026611923689755951211883651461538518864223725072652402260994633535817781911595844195711603575890905581132583610075989810282477869672382338655318871894611485136310391667177296278880545170105888682675461137435464200943841436623696242431818957406738711954471838030816938575520640808577335461807900322592178893889322484359702580033401430040124502668632312249867382713994355234234782423047160809869147649739367902731675216837853175954098005015371156477600870668714968070416775704967555606797772425211333853605311650627028606343816471466423464330424661494916553631556244811231571745647589560269562452455556586411568282075929467504178275426272850166162882610560293572930088981362281190190462586426844916413471306896772938428485168357461362708369419979691135078764365939675961186929030409857924860362222431451293405651895081216704126956763636378603496957728110092248276555077635542290621206421230388422410758230464365047498095492792005536657178435184419018870261828003470536694404908107802645931476209814808772556349932666439272996553173641479488886643933719851911692104898121016799965703171835293730195225194121325542985704263851613682776154643074156064050455761010163258959871427251186985431590199754258651668438563442420490277743403863171205430170219197998767385404482693060679991344788002344205273556942863097046406929883658671452435233983743820159939600800947580810387643477648836435855429211467841422721987036958361112660056083790615220680344117312202866749672276836)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416677798529620899475105623204,233350725497602075847044261,233350430349677102063463591,170161873895381868657915017688750468264,169492229305257371819571281010205928620,11062476454308384751525281069917731178531794094,766340952224800733864937805878286274816799937685859558,2525631029539363665576119413992,299840317374745192787881195,2456330566888990515666221804783,31436566948994058136818,766340952224800733864937805878286274997027485664390414,51428270740484649876042306912453518838171553766564550437219676,51428270740484649876042305583144314175797489634400699634396571,231612340943149060921592449145353540697388086136850602884021495523963705273768,144901268014102835470890397018098183595,51428270740484649876042305583144314175797488841648416886500845,95279790649544991468625293762811884039256482618680225585311138676381814324612404057565675234347990840010691823119998446786601776238570286591]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 55724794068399661424358366723352941663938763789351857762825139957956816612696706009804158953108797858113859415026884793260037239843341576343613263189138861367286107942724521598073816668452134732489407172391890787439144157512185851892279420418334920633281995687236273843633141622175377838575143620230007219938868373977887956304393667913901071379190707993400518683141292981582507527221690692183940201068256840603994323551070848435193652749023142005497504450052079586118993072766484268901783436248097535762398978240233072176027823342084774183970222122122426287886244422227445760290233157274867020375503701438665882132896875109430630461952742925694873933934538951198414154962440435831543684780135303929674183514123889281512502891614665905801545467616091432109636728613439250967185494310046316557717956355128538630942818580022056807866145873771888891361679302531314850003000725165577438545969893044759497569078660516303361204931736460844297117230345766918106572145226118802448403828913024378124013304277882787694461824290274743014026602167725611729057049872324911369785518562553211285570733499595496921155324404367530427054226064449192288595863258905481304256917645120894794092902467633106770543774709872888342869614037695661501776715610553061953641390087003686689804840930211814187979125139680627875531939483966177681584073982517922436653191421959486838834216008012143713185403373176473652403553724194852855715006116320613981800230339456716537031387442289219032881398591779302197896872174898457514099430557076862543320920306705601970014274591493792794435663013208421263923471745173337933916962783902851907168619462862109369812772160079446636429034189218153981249676321154134703709300764844640880729418550146136903398365063310827109681377765796966421182908738465129351775632677629220987772467032792169210016102833069583392743454219181963452889515794745651412001849649269402411303701945679441896895591131711467022968552584012029750095016832329890783785660336501993160219117926695101995864955356859140297457919319115839448340458695588999639089002261711434679570925316727975678502933779310124332412177388963537132824402561187596525087533795072005859806679523571383956984818073800280000829763479926661430220936656838402634183223174434905725397626301788835989570680078467262763639050817918001261555912499345522357900519492721974041831323673283897802984215475444726986071288053863316648831823394977030642541448614471979040300403433745044685212063749682138490751742518696821318703654853566824570280236485358740542910599364437834765521581586123002660807489275221404103660683483936930122457608945639407980154908862688412059721355861525770355832928601902791261109593280212779443071715492905121145146255891173824815299162600480525833787743229404776354363236405708841482393749661965561629178432402444952512157976860)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428270740484647958118328147669554317988728178222065298157183,93547479519628995833122290756626742531345499270819,28558900509164714169720502517018277,28558900509164714169729298610040487,1208825210115156341144374574237136688983721,5709606073129982796464839158858118672910167726,29856974723800044570495393638952623,2693927995832334109570003906247,579274657343784501690655370805927760746330578144090486994442530506,29856945013239101721368796059971276,18821502261733756071982401607216542524983767471578583271005996716584654663149078916813,2525616520510814460657567411919,2535534551182082530045391187676,742366110422038637253191648981510710993853306435841761,455783187248401928799530723,304682955638128525574450916,170161873875532513116779093466077179621,22717170333583424789534391629164262,4209285085732682627062359928551,17282643431280419404746526927564528,299839431570735084245364465,15659882294679428951925825148301042,233350430457776687796891379,3773383901696425734201482194678,85080734143402544896157597950016794359,3525793483219698919139366252281,1350402617231190600583404881035552682684155,93547479443393779102265824127328836630434602430209,19797454239742965012278678014144262,28558900523671824005078462306889479,275661800676214423111216904,231612340943078302015916121061894202591601341629770089929724054399566372548361,85080734143368687593267697174912053003,4107749086650347279,170161873429843873762228218156105805584,252573441568105699873661650736127029010,257528356446190115055906589,20446778552776890976761374972981038,2535609512109260266931011628851,2535592584787088897419703758644,2179001773910124906287098081078,766340951421826876156680248859918271226202393512455993,295009337021345646195945274,20446778557613037031151645507858237,13827496598470689000246365281918145153307717438,1911609144309518004047603085121,7761508774907961598557899258425944901509984071,459410260377588336681725768,11419370058548136460992105610745830687989542729,170161873717079816931726568628968697679,93547479454263540794378370845188832801473740091217,838164621530065755355331290880129776280983986422722387,1125519959678420549609092317427154372919569816514998101,2535609509748077058486101323606,170161873429871681122114704064650162007,303468127941406178757717848,299842088370339622551301978,1393966071762472670851218458848375999770459,37635303532075701677918,170161873905285388972342126693211909989,618772793472571689475932015966715171001461451925697775195465658224,3070273862641348310004315402097,2535609512109836822241314647923,20122259999118463997752442510651253,309522645521220304209162102,1862055270683437321935680581495,309522645737349107468906361,309522645737428272306106234,309522645737401884027039611,309522645737415078166572924,37339525052583531097982,170161873835960750904485547005328633727,170161874024138517208239880436190162816,27747164064665387052929,28485033816619727236994,34831578539479455084419,308307963849053923833491332,247857392611126455057887109,2535609513880147698007128190854,2535609513881066546688106082183,20771713137713254626780579453972360,309513495017302269079629705,374784861591768865961193354,295004613916182279050866571,11419370053896001170820146198099587619251236748,2931588309728621241824291499918,2060145019782211993387386810255,3070237586602492414321707233168,3525799527848742913905338265489,20771713123199060376950009720844178,11419370053895270776287402880194152204310097811,3109856503267827205044978921364,15416433952269241792575318232870805,10385792179652536075982462998851478,421300393905909553752128196833399811884562047589644529980076601239,10142403264405468647333385704091545,11419370041264683911601628617136781647360962458,10142413177600879592720896649572251,10142413177598518121249085675253660,35049241881443711800614141754650525,22798626846204369433636498041352094,3451292826877824095480317288339407831527811377872227014840342523129759,696978715322154376892464543856469834510240,1611705574600817304351807526466848694251425,307601010027458922206899481190198533214620912898545663124393176203554782916514,81853548219278754286405716890169663672371036008356,231612340943078302015916121061894202548029910026701746385529673981713491111845,20771713130457928046989811527102376,11419370061872180006114160466522159722473959338,37339687182169042694060,20771713134086477167936691929853869,11419370061869746116970186813240384435331772335,1393966070464121126215607244776522010800049,10142324030199653918879105344384947,9817855000189346382991518945816501,421300393905909553752128196824758937317535373929737564746332549047,309522645611285702908030904,295005499630151183516184505,5709671413991545101721405305943557915154493371,20771713123205554297436286510673873,309519988901836724865347539,1911606724244071301171686977493,25151911324185317986770918830911447,1197918893679505051751345317218886806089688,64489236837465688875602799975959469343179176608377647116536962125179990937199927667941910977742780587374102589408,11062155191197320596842617360042228030171426788,2535534549853682745368692895717,6277865078067805707899054675194565081881682977135434444793,93547479476041611628221894394189549038231474450428,3451292824667671253481323184189573953285609402063024724316599386615807]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1625450939841061753442720927963691262902974330078271415042589011629109236739317271670034443940529214135884205137448072833312682754266473062611933319018751075614193399552002043054193311191947536597746022616029576054986853375361128947598253679330608922661574911030569721219401407751233980208613061074786742006468027187222862516724323267098616091008052486548605672615642761039734890272308974593182857818727419020966862363241627024721725473792845967647120974722559272353703938733868322076093770282380242491362473590609183390652631058430690957896653934579623273950137288453434483361759546608748241890009641737741182595984204713252631469080023711970080530162316996915801150303802425045537278272041236048505415961768330961926070386214437391970677427733079818365053842276813081604505391306336134816015828729902022750979881095627988887714988416709929809892909857363390491040120348040213075849171424543663246235690770622448602097435404304409352476270752623035422470525520233756108588095913866794436432415403047470279532943621544103331871198236878807764222399183991813979055472768817807176198474075750730713079060609969929859598094800768095503774533840699496607237107548708569535239861307915457365697104500815517038878713386242540507761772175215008518785030083381236625051838890261744999754295863673763533708670470742634023642420033046811488699504315011265318469285682128306731269935850311857143888549599063629637279376823534552466651904517322226939287921883864802772832439647786449101344860310092918197563013458668620013358921899076875419994929622591880916908900635369852557279175405602197186246189634527464012125055710168811298944536631687910803123241558437153025519836161230172916581690408274421112222829634933953607128295505481541860332832508903827973760537809775693230567994945633174101054146527411412124040380713384888896732993649109410114466543624834015565406108320368156919594996193058361779716735871508114674201937432925317771311085573649307980344284655675348181033659160664441120291897231578429237643597414969322833500999859223545021877049628665579715107563003804013339009488632151999146155409063787262964471589542818280655700446006384647480045186233048183971360210685408166608856182655012304131252949729375890585743450225090877579028368441312702868421776438065263706596413445381455305916456785785890737500674380937847349940262050554135762825363318719840340198168930075746736674190028787253395359920229426811388855642221365591171495406516290315734396402496810200728374106136266339540518136155672302725229877950002295547411876559420057213878968933439944355762364089250596309693422442322216219917200796232426420935610272689745190515983954448802868136012710428489487692562392132957598277128847681504435588263416416467423707093398921506476490848110204140448563533436222314000439128244077563341598937274604509093646579679712569390205498756820025415366107677904692890769482653292561632518007010211480861680158891034806425786515572777489785257527581266918149600281934052480130255450976577379289175229856996684573551479555158807459838096995657060245268574169924845071297527843961752603684987241894976877158165171608681115208642879866062417880861616277170127672583704748307190707833517980167631733494492395662822252349703178321924156402447560202933906526590479717290362275261570256103245856159458649995363613095828652326518421089844878739845096287109832)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2003694244239593284820303308950414075408430,7761574111783056950193011437231135927684575505,2109668666425357072103407104274,51428270740485013333527660873399016059151290316554084342804782,127330231001706762150377090232723106589438278869230123610746040071772264689352546572808635,3451292826877211082296732664879394019353529868363014623672871599976959]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 196590948576213191692142544437224005017356915922605872529229033518506602407161946954320186609247741315153206251382991858601099740425934519012841037677416739721161084880824150305013747215385087386643336087628586186479502662490255661221129475070851956514117085708563643806353270516928676213204773338398718217994784910947114786045691414215406905107190268532225315379887119200174693044265957460694456051829316175877913199336540928369496215597245744111204927128242866361291014343939540204454646742883181027181890635299831767498309723006264478243154104966945756906173235231187121205774264584512926709179017250046874092677306529167664490807294986610464411779746922664133166773582371523747141403398214228179768623484743440632947054700044960223736701828304762617966025163137735821273255541592340921983597622486108200549271618480594385991306772545678868466369446239425328144404944377328791488470605296226449880708949400504921482851708827531754986746563536758687832986405679924702844734805130657428463357063624937143637794362715821266043962459761442829099673233143670652331715184261267486017941196766778343751715680296511994532231046527644802020231997463923149225695863405599994484234062041195512432548013049713525024005432289723356682226420266583676985019352040572287771673187964875472766207107333771120111671101881926607230864665676657157275690585298458468329451482729072686781651474606564168506140577094071895519232868469159978004709643710026301800334053806927481867434925816704253574007636620868906470183422186813343033733661129650726949850436406385282975192778555660573839117050847255815500566616316370393140897049112373973758225177858492675684140428843782541319230719694238927628454230521296899218590960985055004342470028736243062230433347640342903411849858355572338649399310906861587824984469312712672472928870069310438743155336399259992211509744063633600053289163063328915016390171656411774305226028190111696720296932429367857779946746445058045151302935034589179724307248901062186360157466372106971546603170745974475548564926315372410079095191232705974405826035736147944427428982414322884459912884212442599279426819391021583003543081782988868814070770600496642919847301855415397269008613735053805497432250941642635899985303228110185394087496717442836746477984537642064395204680733950931649256084034316492355190946493012367258881537507123806661721947251906378372935855161959357852957807298687720562249359209143990221746994965391093268410849607310994590856284163463144740007535864012802275859456182410338496768138937087930483829688297035211524413058809870016855091345174586845538271634102469222541324317038471965689141039705500391433591707820811931378174525368301917955281876966282618847020034094140063326299705196940189326058803253762993886280479159930615562916695355556492)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [233349397223942375017853502,1393966070951057438417341443086124361691716,1393966070463982463632580004132886633984583,11419370053230251031143487742245743948080755276,11419370053231305914513283767158651805533516369,2535609511519541016289782772311,2347382170106660546211473830488,270825064271948609182184027,421300392557298513475015300091412800682627846386679707290001027680,93547479220145948146829638050006116023808223752805,3525783811222792113367361434214,766340951867972469160765839005283919511619854917841511,4468072241212076649,20771713123205553720935951788651117,286550102550648480237826670,2476177510334555939558418133615,2179031999269656954806230364786,1862080658273259230326254088819,455782891505949020666507893,36601366995456180859514,20771713123199060376969804688372347,299836627053095747364762324,766340952224544805634883729141771835361690646983979734,2179007819572727036320462287579,5709671415985387303434368606771769558005461727,20771713118368079555074950033289954,36602375751213432484579,3451292826877211064337434188388427874908768682112956202066146823975652,1393966070463982463632580508597625067385578,20771713065169735465631485468324597,93547479519597754999760122984322323057456677892862,421300393905909555213674555465333537973371388822403953366155375443,28272990837786951468041849141958576756169229819075653888429518996255781887]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 542064810753657003729609162017171784614820808285057680648628377034848251141924891194755200705012319584001727295432700984791278661782515089272061071513019526116859511237650560083144846588702721244845060126565120244930431303180394459590059644409198936909591617746220934766325853584489265038142772416922018654675598644777921066634575485541243394208012583621235366751912506850429402609955874777803062058828844315159658108972744554747200944013587836082302240249953894613164748424365372561320819926740422346622822480069242848874315430124677739145447224313934214776124502526599241794094933415497229157468193932387361513719895118161393113808599173355773020822764292508908030309048156549642412897110203644213313433086475608742666992432297210933430612863360283979404751942946473633439181198499529555250450253631939441309410174913888378601879813600428608699982951952014587365169255342831208754888257260046683499569199524619401562167894800376015158380998930075297465641481394310381828950679634984307786888427017485159998228000705550581910266505661832160813055024546642005722274442528309692147981479235715205992501624460118928756987590686328088533102695451791701944663720884427614823142437970981087698838727886180588904167674354819762274742604962570188999404147747417049796475677986225961152550643990030194406384733085524569539577111762223943948296457384810420605052566012966515801805441626271751504161241847102080114761603443771679218283729317811533985354008424960092078486318801188559305629197073024988423844805546406330783108924698205760985017293872646792462008201122709613106120648975836863086374672752133350059191464637070123309662167861377338680900587291320555851006418512023445519540293468879681686951758070937450110687282270513993818247354338042174869048543793290460192891596869044348184410941529589352305562363227493326236242442521008658912061417968315853466444248873127909545038558009864833766066443241671429503994574072677154069629380760293778406193817979384190899146703396635276955938152079246344533811120631413030084733158197077823848385727031931876038094447447598418707958354898052754857950313965138938286007426040676151916329550524967398219822666509362106701111689223039832919839754637927940871216387346703832896254900328711368357497554646109250636884626445295454678093519309971112915460274349585777161963743266144665519228976968660292038349184833387726387453289810948002156940494386954243183733412236390710191431748348339078757838119089878661192765933941197342519304566229468973878497036505095388572568343374444628964508757898815784366884548262466036359258862829105488738145137549079559162698646646335493694664882392876450673048275673160521517591594072019177577659419404241647142339860628949106018869903242901257075969386337790480228401861397555457600772352343377509002595005071681393493503529437571433714408008724335488465599063947623962810952286480294330155332210407065245969944054651821032)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [298632424608897865702061111,2347364037990451962417895617657,93547479519597754594102017717501444746300127687808,309522350535431527503639683,309522645611296707420566660,85080409377227024261376313574648886535,696973397598874853089400212283004602070300,309522350427358332196893982,233957758542908038501125959753068197154,766340952224544808293420929595110534016795779415127480,15701630286101130972461683666761037716019688889,85080409535711157093089782210996254140,1393966071924642814791333786354762878170557,2535609505025620488226182313433,766340952224544808293420929595110533548392816370759167]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 899286629332910235159456229234078866580063783375504967228635654142976835334603261378437446554126268516874182939498446646774296966227063223915402631889038099656216409895625105233230853710709234701033445056875315562936309276902105832844276019719439320500919884673456536586311773280237040515259601120666126466770291372317452517716885285025934178740253935423434323051915124297440564578356887624698053963998663544100949035360486306545029828846758298195337109269578622885899937494196247801761226549779003118680963968413498124438452735120150457528964855457020897185467621619203915971939206364574781368862366812880360479741477841254495539871866502945995460980532363436381583568030012060739972878839460792734954011358520188711638529041785343553828861623837857800136509302805178217433912887268404991497739465377933949747865230790938865813360686142349144389525948269968961919734273173087117281296928942556922858421263153240323351083264206130771441912525797744654938403294276933799758579207496988216776331886664832571705096090935671522414041668301474617269934861117759980133887269020307014497877223236010392329406256918697207753486963929472102305392540434390629653232595460071322591145173344262377541945669941792225010037053518992794746201527547506672555368079473045904833692498670395958016877042471214873435676502184300897175281104552657777491019733463055026403037774185329088403219998157011848949363860292534576040018745574075093702521003843108909337260955417432640671249487361815582356983573628233300494462585159864519387570420469401462246391321618624251295508175684243911470724161690997942354809010237002322118009334711076774720262060111552690844896839969324641705198919830707151645070560580159762768013616538175109354427504424371853906156386591483016529346423380814825811421228151548062225767188723668737743062266110922042959242042035233913826531731029411540710694284203725773427523068128007016269867366031865468587423587276397957344720704811350183130709912697674023037021891241784145617066485909231900692476430251673609690370623394503934193148170109154974298394911247752212939279931677195569573068356622966778372785852088074707087907530529778356627336761219779321368551274410916679119788829910652239445646780540814923185823378004969269380809287975814074955227464588908271258360005797182359897915666478204396963038868890533743808460983932389849229093031676703828530738345454142439326792754843963749447714782958731316345739662717199247739789694272652392886303289549341113012344011882277104341131919013890749122515273097286207389348225051442478092734096229876788415128118212326078796391318075292081626297272196961808936534806183301850937060937699116584249774513303784733914529402527391231207089123417185421815451354395746310185505386624124104515789809023662476737548694463395925047330599383026896623688993237544995421994277)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170161873994423117463059359125343516165,11419370058544647777600343959655938076159227510,299846662856510779992323704,11419370053895352014873006376421810577000838780,2535609512109836771663780165246,3723878398533872721526152509056,1911609144309572031849968481921,20771713118367046735576196724012674,766340952224544805634883600396010553497169267705460356,180784176036588914836150370941794530950,22068380863840977474162800867194505,147561995675193791893482961208871532172,3451292827682028856166365719523856898938256466138321000787519154665106,83085918346412105287718057150018795157,577178715886418113692707796806582042572438,276871759909884330202281631,1372178030014690700431265479841058195191470,1001911596980225380468667250389038479324848,2159197151871067814095174743740,36601366958072785516232,299838989010817768354100938,167502200929480525285523491353893484237,16414698855435700379622817232208424775378581203,304684285605361614123316951,11062389306129726846336862249303605794301196000,90623093195822699964796152188038911693365618063080,421300393906050252149913976669843545581304669384843830746001684290,299838988722587392202389333,127330231001695002016206074000018531283874809855616098621385539544941688025738465702033249,127330231001695002016206074000018531283874809855616098621385470214247775378626823916107642,25385530366486105667452,421300393906050252149913976669844113488773571631615701269037692811,11062389306129726816620255644338737923113793420,2535609505025278166274379659149,28272990837787555148694285402831194346247114783245091216557018969259358192,421300393906050252149913976669842815355137816039010315449797425139,1604554069186609504696944801780,2456268906358843221425736366069,754365772113125487197521230314577176074416009615161343]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 653609263050525222701382269799716449562397896170663572622623776429492234044625218009701786675274023191259001679525016415218270468984685168708694871851840410102038394670726789806225842332164482235808107572156842333681500252915303749649538528547651383070568352144337857368565986388083574145302539365176504669547620398656082420948117089547809541724693013240745992126596236304110265800744531866956723136232853957016662500715955686496708989199072728866014592654840011549770475961181400930900548914379035083268104619267495544843116535934052040792616061938660185600989612132893088770609203748503609021795787892615646565513894997965019919979406759761421059014493783917854819114243278639573319963037163633092346249354168043831776107920046227791174984479321963477990242497541951620980565085277233959510899763154265739639234151709914855072803285934773754998285131073849320485425690118676950695394575872353727858060776671849318061801864356494409244050545343265074462411480860057726679711833200529529578102670661366504819209426011314003396145008942906120602502338226833204511175750723481005357518471093825493076488076184839663726072248147735780181375186506239668382214172459470666974841186047705674789455429657119977414798333977174368501737033730318113898778181712600072819984827506196874515342902732965846439769853095512400601331361898968449841709565130417768980515204368824902280273116385508478368803146717616343491242688345419318637114430862443952021398319315489687157306451662893016115928175648888551391580879070142096872933641693531514570387074514558712197142575807535737534969967418887715682981968297570610785675047494425467696022825454374203937311099006830328821040288232430173278189334568242359643382489391242701053510975046888267596080751328885973321828628108236149279333608618762589264173641514494598585554265505881064980356508336055231374067526594440575994653535511295243811253648851729670777582816853211017023526980945434632400218751583928844256075057308840121465058307266977136082274303956202678115630138474019588894667414653429068454494859239239646187455974052475740044460813163068118337783076523491952918554829361420224197458598088066406984501410029613359720767700432110874789044737553494702832236539540532611861704699548166708005270125071410301311536620766263604735447061578221374539154660725624328370709722041288163528565956978407561880638471603199472147042870695274901808715115841808801704023455505185266609231262298448676082563155213863271427239632883029024136162016675478243039713264527618726504771133464272604543308023618998250511230679774136208568622112889667834800555326607138709586550550672006594196387367430875519835221349847115932149435917057404411615829515541949363556778978688250874792340531983145482418162824137281470120062018569677018355244896438089157211061983986129618911321280607422086002313792443971357847260168296011305274248866159363976583837702591503062754)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3525793483662492838916586092564,295005647204103772118824981,295005056854223827994556439,20771713123199060304879221811951640,299846662640329200445077529,252573441568038000027763231499122259996,1350356088408964166089430329476352530724899,1911601889721474546360600410150,299839283870492571555280936,2971186666981141018193452120105,1633520199447943741531267661533531899836461,24339961226686310358480019850049584,421300394004153913106245815371564562858673884878824316837702645818,70455412472758985807693058785398700091,295006385127916516320360508,295005499630151179220858949,6277865082087247676922709858362648406735602340376219727945,3451292826878289974124009812367842816503949289072419326402136389695591,299841054757925847232657532,154206107413159216345323129476991826047,766340952224784371732031255503664473002294825358964873,226095842198148417166555274,295005499630151179220662413,147561671156641343425593460808686712976,167502768866715606147261295601824970897,696981374102595161235098221051679571753107,766340951867901677134868083380038603904194070966319252,379621155166037741365803157,51428270716537945191732343403727009065478330219116284289890457,264781025523790604961167515,19797969284462789194645507846355102,122303661740750168514241605513676732585,32617194543530491230403,93547479394373844216283292919469514232000227260619,51428270662645435995490189294753041356836104408569015064213720,766340952224544810952282599077250023948334073995049278,51428270740467475180075218846791184833722160485165783678957889,51428270740467475180075218847359092302624407257036306714966338,11419370050572200578816125978118289478322927945,766340951689522930824979486827965171185665451779471711,28272990837786751483512728869201313921651598992294801244205035917087062381,27451854001304628017521,93547479220147278023941764490318611737477997443455,93547479378040290603959386293355233054002784647553,15543241089074539055469875812703296940082753290219200284671215164126186473060703123915,224372353487793348142412356763023258744951660312598950831460546611304199862743,1043089252365915127336216352011595026703629639298872831201732036311465732104590093626319288831]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 30818536039713058105867501883118964019234072060681756823437414610940765296931071562323755906902792365888939159022283217980324044440353456457234338612865084206817558254864198436960497238335121745749041760343240388419548580614350603167808782408778331850129689405218688605887231340798062619009298772660155403419782415741888390126818317224251459435691115601211444473766060106746110666013877136345774605998611193653461057667067066978753715729904349840803641014156885461017030556608088799032430348401926494573056875001722309165267719388319422016347638350298968434398500013887941185541046992855930972411999235804473681949016038811010750572826073670070228134539781984398891158999104749448166631497277269416647578061346252183547580876772519388216114364653356813207139801252356950355043528960604228625435866599824729767482860480711794910021026566963497988116162538966587172710140128378798736648715058315693462623413830763030491062887891852051175124657511488346221705869328374413609228659297601416347351640906630612234809640248646540161365334723151998591282778092942361193929995376949760857306756451462232470506486440123876838534401292572690273314007002797870477327192448135728010453655556141034984826817229063024508924448921683524305658549783523145702703048026860988443218778325059811183367127447810169555649444997738929661436979385385497059514232041296240438907990123063638074392673373625830322671941271199233466291704664467567373049955049021308092940108594468702239990032256026997129178298985546547448676821206812257726068041338710836439154968269792396427783359242833938263356333922722862025840640748642568213795594553950719727426413343300748406595949201327390534946018257560228136134100969097650703465732892395834664769473052439328622375995467369592390817962670492582406012153095789647694837530342300434111313658260668650856730597661344272184852117832960792870695668146133725989257401751679550329522997760172713084296143980907503696163459293855667953997018083480940098376504710680455913477580835255506912128135025013658378504349605772003167040817532594926432056812656381800933471714664082526367624809804614046270960432113759301659482975741864438108359367676702694171405341335741225177557237175882048349705799915472605210980760119818922840574770383116769469952473272596885026223311657285174993253108349725011494719197016803030529099482445087100762145729687097918722311523110908414145577499589566493603027530256103057656667705096269958430181568626616032495158627352720253265700771222271848804110020113332405145144062708664811107104888428927937309929668742002698802978314372781204144320644024423136271426470889834201426944869314857233717693661282171081991961813983838963526223098346896250678317357548344688719373823976858870633040484511197045372717637311104915266451498056297445366595527598624195558921927249891410896799748917787385851769791272351796015585013979612432706859029734261033708111661308301948132936201932503772875073341444029592821465444471265261240294156987899686078812)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [231612340943135896885182934324120708273922118023747791921567198647134591891983,421300393342038000238256517051090430890678673721863972176548870675,1043089251880307193451400049469910578718663735810450006292216453698953071381456043234071558685,1393966067137498917906702862912769946860123,24340010752750362258767647353649758,308304569143664237196786271,24795018356953785481825,20771713103856247263135734134782567,15416473547005324375427447540628073,83085918475215905487503445102160296554,1328619227943772025456211513996613356403307,680641837828544597238070329682994186861166,257528946796050267701951088,229723357652880235920865905,12668304256735486116555657128088172229097470582,1546391960507891069442593050284326388546167,2535534551182010465854283496058,2535609505025548430632144517755,24340010752750362510993420037798525,2416744297419774144185135970943,257528356446190116398086784,421300393905909555944425374122145015112509330348312962361963821744,11062389302142043096689572502043929827505257361,2535609509748077049690008304532,1911605516941763334408210267030,11419370043258525845882061123402025063506459554,3119739471695386651181347027876,1393966070058225318326323405739577683884980,93547479519597754594102000787670011665230539242423,7700155583381474121775351945533075682777320317210180402105,2535534550886862534286651210683,170161874024157863415554685660210117565,1393966067137251299670534757736477046094782,2535607087174017294367827966911,11419370061872180006121415645149743909730761664,696973397598874853084529533250610395659202,309522645683363088960830404,93547479546851584294371354944872509283411419773902,309522350157131355680291811,20122061928712178426980449050704873,28272990844371180291611196789325025482067257202772715847486022515536149488,2561458246049858016141567709434694434531591104594299496787610002045938,696978714916545803743623462352656141958132,30412165820842532569401016394427462970789521558711154470978220478353690944685520434953597111090235934110228026418619054504959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 33098127437198676287636036617796426075051251067035353766027230133158724257874958984512768330921587751580967150048990237346151409329943582549314522149731842807093085846570429568787149963169738993737474126385123887492971748894678034891682241283910604168955765507163030739951383925425037222338580476894436069553533631990962604567809027829242123832060007153652834726064277679557178178645603352905363900869410934852240347307425611817914464133294952340269518692174544707461903071333079740832101472886886614562752411784845847964574454648689158623863520415721958889439551561491991803847519590690059085881207332939964460866175299039936833343275379461112363029130056005240655209356449070340262480668049666142504175637727218914591366672188209618418913678182013889082530152835613437388383112110798187807155478813588946553245859740274054922091145892902173599450885367888174796817067443442628382845138583732956552986517553216625746223260583906135602426983932741279952973702988014072429266509097776145242869426509060214843733390090115818991370173281161986303325670499444793329646323351844168151459597223071874579834322546375702746473965815481254444774369738530607874526584767951266301890609748352212466791755126136146031941341802036824920233574699872812538967230932649483587455658734816912572860416425221564041261023987516443102116524807692330044025442569134557619517914489165239409620787615712835510903310312375580722815371654033888172148579756827985261595857809055994326910274719483642407447614550728265543409319202972105307600408596027394374338442099751411147196166566693789201768204140083205193280172814770879219556037751978564776682624329610716859269717194576966689087874674192976513875826346618162532687919542409723253697565908239523591649950536720901074682728458601233495115854586056535655450710562693209333755067298155522562701509855530017632629089658988934184350790336929790935500931701493068362738424770937152999236615729885999899909066508671245497445008740493949180508579862581211221684139508779600127538533000742914242873003818600518816340418230401603662163478361544250343322503515662875874562923132516164576066397617602727776019469176142116792726134427955511928119161689056991958120498903452343468132242224569774315555912573433723290651294252669955401890951113316134133646477232155298221724796463911159631390006271047439408020857042491096355590738240124824370865980550970378686596237710671731123132035634094409515140159492697541892300302315985475482388907443227891121780405328062060297013841221049430114232984329288227624820255886493128978194655091998313845181489695027508495276475904414768929352996140530986582597899283584662200347408760255324894092274622733412407823050009638602366071205945351314972204548230610993545279358677229326976935492897394162288238453752620888138752151603353474736910987369067741483537215836677463638576055115378596110443610508191085919273935052717204870627550116475182640202876767000792864473348371439807757763951353853743551998592665007571375572935829341)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2535607087174017294361921764477,93547479546854240154164967025529733364564767423616,11419370061872180006114160318948083975415282820,3109852876342722333381017648266,664272391165903886100738620193052010527885,302266581756288502347185294,170161873429840246541813324918462889103,19797741476890780271250157168901264,11419370058544647777600341893026098067541834897,20771713134078949923535315331529876,20447154954256502023191889649482903,37783526007417282215065,2535573241531181121590555884698,93547479378040290603840541631584515274972655139996,20447115340175244891023092877507741,85080409535713575534448358878604606630,1219712916303547485588830417738209014070441,20771713091769940636058251270765894,309522350535479910310231370,6277865082452801497630964997154871272084973163319282875755,229723357364614671102098798,85080409535702692103018822832827579761,766340952224544805634883689527694562744256168910568819,3451292826877211064337434188459211260256565021640882043516874604887413,11419370057882954763642150498509212634524630390,287752387272158597237554551,25476925075622780022012931720265081,14006555826428095419675884380261923514299497850,252573766086606169696179753577711156608,6277865082087426082882967901469505333806126603621052956034,10142403264401188948662890536418691,309522350157098365767040388,2535607088944868643863924456840,2535609513880724202739897122186,362213089982440110688670082490195562170284354161917338,78432890234032042227297744158949948827,2535609513881066520301169196445,1393966070950958377825132762986270775721374,1393966072005881391925708142597221685935521,13828062789775710001088009932119039520344325540,302259497341767516307963304,2535609513880724202747413380521,299847254161309967449898411,309513494963285463441128877,766340221563206829940380081563350277705153102710980016,588075060921531483399199931770689956396468,10142324016896008946254645647949248,20771099043282586906334129121967555,83313890119837408580473026931464696623798588718544,421300393906014318209023117288602974621340219371587252211085131243,2535609513880147715599314501100,37191987073785223626225,315254382336918671355528581536500259010234007624937172728824762784202001059804078777570949319297145159917371635842559]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1547570580379801820755994494495941167624539630381261052624130587849159409493661743223543995317113807209552016302890480194247087019562838201798124183474643245726580600696132447301133478019737800495901925997656668439258371429497032081891045067297424007810989410890438860428399143455386472727378707783220081707744551706424347141991242731031666097529846372362874202690818521413315267534372911259012169703278371836015852560834562220558646253707411310328734066913630054719739122606556238839397598051667091150160300552718735948919999119283139238349096210616218854166020587790765483787485788370260690722658839254007365871577139081969252370968020621841231498881476298588545304788219146275567039583487164932717932412636762419800369472792295887356194609436357530622423418077185296945513786201869232018477627716175214509495170250452377310308046247907389650442197864197909338428872510001921426229421852442926643356663058382830794877464840556872759440137749315419678105405577045916058296787769834359746814789563590237529354982061895497836062938040629483943505857714091429469909325704700746015068645684348217298825165785197282389280483454769758273501638421540306898427621910625681085422980423719116534994106304851221467704657785189946480016136865788536116181288170112602175449128760641557229177310745297343794903280362049210070832559751235337518506416439533717881265987879715026466117018333945973907596031788194155728067718297333437669956325103873651248348390984617975242033643074475652593335047199796338627230334224604638976511753892392655348930840884816678282072891499231993922359844681066258844101401847561328434595536318494996349632200141081794520956700960785275647876302964542275351799898575700079372329663237195982115295410844758834886346545983176148598119705503667320918378141913490578580436736548722909650575929845515768676750126400853744024966948039995759097730791320573211407373537821108860970476167220299985986263173922637928893423165192819456124445801374325004054191775399133696329080628405684391852203328226899701959929210385365572024683319835391120261638837476828172251134817902831916938608999010899022511587591618467029779808082135094796365361106446179324507334141886746708424277993292043581479268365028471342938562261172964702841415871682652370266191856578314004647445681467873381363047172713611423103586420080885039708207610516730672640890507848067693953162103019892202004543006288352492287485548891758581958756460573653589793829823315897541546694158232308123220087469555073218744226857724023331249726167043398582075832692280745337201227185923653933138361011763080868419734559570549024340201807734276794076673571587182575655734723421464116116583996977746281560212875615439200324724750579138439764393387727584139459402258338061680380681648557348036453173651985783363638257022372070942451144566164613619243996181645089134807194324504806164759781866789977178050350489572349548057516878873075429144513111439398513933556501004888594278551049418369012335130176488654191763522270829400446011910005986606455125149447723450609085088154264)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [299846662424145421335576118,766340952224800705285643460549914699498185869468549119]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1445353154640982195762638627669458472806352706275693600168480756051432498102399254428391611318372431148715567542533507263075460552894290568801399282876400901069643194444124803757026705197421683511594952277221322073876592551443426498411053857450452921281867294495514466582091726115062478592742002871406144781384662985845124392325254845532762652801000877620679423317150547332591884792640473206239602835271257762345090232162662851709331630816251852358509288913559310620929967373436299610050067665968164670992926542195677645758835625753936475563823050489389770399158077197960751729926105018969838459648797352299062580174720301063149891954856028378966985237136590196210590811000782950564916129540701795511514323240954594239971358863050316059773931668768630541173260676132769837773243813701299270798725376673551741645863562130084351007702658850482626083357279075449773855852038338204441577773538284451146371634564988018133537118058385375667247409407952830323995551864533164295945760942861215213623378374045043001456468938420376130883622785837208673811744954533743738458387959532153304595418511727438648021250135996804087710775220758380792968039153105550032783774994300630303170391844944129574732349657890896156012770368878927775390823855886050172653688744930398921140574856272497621802077148890056185044324930998092160031982176909416043694531103173412056744080353109873501759054237266351730531226493896832421086497618418500180575985829188853874026047102632622940690957301197369620048554657216909025387429126605969416205929347452165377312073708863672595535819790693187626715840893085693886340891737907059447247711759465838443322327245255757611459590538643141705998051314614633711551992408991718428306861797996677099948258081114322164244502203569601191964451841293111702590720493523153728537022842213314057800018168783290707544732355227853470073748274043675720857395045354367483714620438045914287448609212519041940658960078885860659725277671820485535726528532544384728884949590730040327174248657600998458473464353225971987994267901022302000552028240608378126645902198264663394877295685716007283692789472018245305415723809302872678272599180539756958237441932834464998828321405051701034722789050690307898701755290432865100183763651252422014008071276516097642388836897185515954026668253681347392389977261522101635660009007945944236624837707020559140346950131432051035032107057734622857110463285605345439375754412013502907545700887556158638724599014275838117263120475973603730983565178519146133117039174028600100666307906920932327482553946823244111927019930713844063791463827774235904460383282464649600024777416275898255864234563839019834841799758364734226679404900006294648020274907172874928198110294003706476226208673701907557740441640488233209541496532880849642946781749170198266978391026788848952772)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [93547479519597754594102000791654526399549774675968,80427868042647220530197195795442483201,20771713137710892668906816194723846,20771713137706170248380751021064203,167502525319324692124102191981284442126,6277865082452310772362856151207914869473722353337590300689,34805882676760835217206694120439830,3723878398533818643129607962647,3733916110647096601501096230936,2535609513880724191750686425113,5709671415984738177134914958935709228513509407,2476164204180808097878546825248,1350402616338675437877422097699664854401060,10385831803403870842890248682520616,1393966071924613099395130740959368284356650,2525697520459190160822339780652,2218655741306886344726949969966,175075022477889252857848261866118924552455705333361565182022884204666214906324496115613746,7356864657108652269365480748969000631875487073963955339317,168167626293144642125332160143993225270,1385311794138452205619947941156639663295858431052094667201067611615632168140356941242221871171,29856974723799454148540266781786181,83086567542020479491331627350391308358,85080734143412216007620714575462940743,2179001770811017834515887472712,51428270746473883942636274235913014166872211558667142790103114,170161873905299901395344273400474353739,299844891680778949317247052,19797890041791246993900453969018957,28558900509164714061609924083761231,22717170333585490824870647099408465,2971186667128732985183248466003,6277865081356139986435743401962991621601529189872434561133,211586961295182409473638510,2416686261453242204630790324335,37634745028551598260337,227305653569562776970379378,1393966070464150847656882146173409427865716,766340950440485185764019644493904428216452957643096183,2495990595001978371718526419067,766340951823289303018977488869592669220478583346839704,11062106187209519214914702477360251235569385681,20771713137714582828382686781882584,2535607095586705448666953335001,170161873746790376989276116868139860190,309518217960358054099697889,766340952224719037517582435334400410691107962427425180,19960188946001376596152325422399901,2179031998089119331102979899810,766340951734124439168484747022619378938768855991206309,275660471771954005077705126,20771713137706170194324359742472620,2535609513880147728799359812013,309522645737428285191504304,231612340848790898916395562103892037310877516547349497144016653990191698690491,170161873905299900361876238717496869309,11062106152649347777103888419183591799576117696,766340952224544805634883719238251963818520614255608259,295006385127916516319838660,1393966068760151112156425527605448200831430,1897368297558578607404029053640369884699189239503709686900678344525323654086312417,1792745134116903245682562187747,38483200980066336039493915728186618987923343590431115620308649156190249822668545050915546428281398595716412293624,103082735392554818573470887231905269778601290162186684711871330259937896256504130797595103867863613951]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 7652015892609116924186078908625142449269204006790080233510273239046461212600829099895112102960304536161140880973258031060344951624875042096607854664220183439263002543009360374827374673402841145687258707270543938720870690410581125730499779169013085084980194219899776371682754452377982709995981221646996459852825865083567886348483793174505623005502381556695245709489682641683980537250186150224542950892604312469054751874313786804214666544737141784836651113193016327745475113817778763138902233902864338198729356040122408904852225367972570861912658232972382919636198085027335576632071413097347796623642514305860183469357322382696434769410018805560397364445086118366220685911965778888098887215904412994808000310738094470700865472523432973325463607094081137690215106706115676605721029067880437276781072184178240763268221715811026429852371863411924800567132446188751369359976783119299427145721320131284599683639886048225349340154930895644301903502387963213250669924190227547036157940973687336706521591901684140146777136480689833287513652281154019798394226265524903185700185268557543378376522842444749051232324313405931707501795493828402416074411750278256348008499421685234807659979763912995973370431386527973354268914901537847493093409157028535065392572378613581179657485082205592910579967418501651564619842654367942504033746770740062651056324698386192751141243352624974779899508737770157860533293757815522397612846223331305078196476240574025583947099563214756422131669083837478333473934793179242893733715706683565393100390899331909042119168589605114837844640067347898710769334022966046481670116589934430580675876197167750985646519113243349539686288064251961292070995577720730336631690386969854287659240633547970335316333413073441752899816877344857605164562495994420433412283228062991858132489837064906227134780581601349616358673399676117110299591294657515689613862306749764238327380955670359475129401193865503601766663215558611025068571808045930982307005879458210579466364184247924930122475761334003981388312096932843722054127288516008362243743098366396545682745796630663360960307823140011470049034788184412984676648060135069649838501673368443892945305137062937965127464170354014221826330101727736106659569562766553501517889818962678857272768596401868206713498024954262225515672966514767032834465160387179358872281696215143210318707916056700573228005884878372726780250907865517758226160463200016517641370594442065593875306835033040757392054201154122691162203667642194657410759771260033133009376356063356636691280443355991900863852779588629331662114232094754411205689070624250035888303063816062609545619842573083049069912375164856635516419730597735075108783191526326044412573974686462568495176436207323715601167047337023328727628029672874468535304963878779914864836942846222163445499279875444164832977438041867719418648469184580584753651056732130155040766375233184945945476693926927601872536746534955282090699354294886045733028392092102507270900550908900344189983562901959050327298644515191053720689756745946918136329385523022534974456861263345035283318273551369600269703478906497794516)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2794063141458908241483141919572526975935129123762379888372674931983344244647445206,766340952224544805634883719238254915297572407783867151,766340952224653703303133615149415442766481062930826217,309522645737434871252829163,6917886216696665575207393968321474595399871075750861777055674477339561079811569700907845269269982747141161983]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 569632792897469422999033690808915538379403854753354924062722225538099983549299542083253084935950570928088594552476766228472448269733689118062095271829494511093237890293266136290485495461097062653263096477884264601537822887096761928241151125605330428374267184984696751728368167849829385231650413013595571418634547850975341435314051445411897508347349396177562856629651585320107447095587291977276648998551440778172040886520716492531429588407062815491905957037831253526289044378437890481326500778615864605473524065027736234367806643895308598881521815014208259945107143851474268455380578986382500586161069256426955852378958712151317380543429046821568092367474429699546029629743165326899438245769190589011517729342426311466768142014869391086093311116051678161782604335463191430595976263749480436933195049419931998338325957085055560320487808660592210765521275786333648637508991918775084560966280899473130650605337016159235768273985723202820198868983592052846471368388397596593054486094302244593661726091536231295962078989940268390247675451657259848675623501385352168824193495345486494977525484983526783050983324829755603224121795193536061570209511214496885968105528802831427042307288605575214019865354071312294551041096977109350685028824613217797367779495232938284735226612419945428878936076614759830969204414986852534845743136124691889689193669884978530609266031830279951217508119170941379182099158326733440575210856461737107316808028777630906838620817730055946929360376026066545828490042457246475752544229430882998951962555889994535056629650396984185143437087719545075941187417020140019226416792212762646082817996784491709424643926195023482555054170857811033558245270820586649115559134526667126317624873893629429721915513672944767894958414284739936170433168427727668062031924062330067527963665090972807961005078816690172374132494848402682096101062746180782187344526992153084815390694635827720925617441156921080474865214816489807780052882167586311204855765485368901731016404858848496576829979919649974707960115637320023504637361508057036674300857167952339156120861601383454246947077275268807324303331340909854118713509362384497465407889440698803015293113523327867056907865755338199766037180472313769598866596952853050020324745316136719311897544789114513045015880546881621484141159161821586505664926617292268024355156851443705139174867398060553342347562622602823125825750803903149737724363332904243258132580469448427974099883135953837257575434049512780832539034893887934290319742088174478080889284361802106712013564514060210601210141091918560455215690596929771833424598216027237738247767703411604016460828450214652253997953908942552955989726532525270458195948317302509815466470705115879663175632990747670355655692751083681309961189271995043373)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1393966072005861578843254473679049990226994,93547479519597754594102016508575625105267104302297,1393966072005901217106274625092999185286364,3451292826877211064337434188459219236598164727635702891966837388952798,309522645737366702875657439,3723869934872201469844639761632,2535592580064181927607917921505,680645160006108036966635900262053090837731,1238086333625290016693999682789,766340952447868074219784983470031079018381553337025767,4199238910695999567118928200936,257529684611763422144414953,766340952447851737340911932169759147699881094057182445,766340952224544805634883590452592145265753816838686120,93547479519597754594102012881798652678742208136618,93547479519597754594102012881798652678742208136620,696981374102832873534429055931778861942192,2535609513880147704604198356412,2535607087174017287769415796157,766340952224544805634883590452592145265771412782826977,6277865080623471074985551435182812399236421744995598583283,2535609505025548417440689440244,766340952224719037517744704525631747048103052652037621,6277865080624898355345364619473963177689833553581729629687,838177046301050131909720715746560582182348101421090303]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1183152485437082697199778996622326379674760861074807152867400729169273467457829183474577414567089429908764907944208036010782045343318963326150936409455411507257803701743780152978246845552567526656967364747447651145070503686481624745477364220178072528830307321739016807751838138213772534991842103301305070115294181346803586271472004432677962107779975408163980862262569319874762290438219834413298959456636083849528687188063248098813295018675823349565026992675221346759012984182134690952230201017439648670396978002237496021588141358814781304650660458042036689688379780108689408481427118322606279915153545180195895510206787973747063003690745373103850985415872044368793715897019154216099831767684815374123197128537602259655356760489370553314977502316868710851158528440523129784174752041470330877927073783362826625769757705435497689609661390736707521854034303011191665536023563027197431263912910641951241905825856998242579333697993010372456414874224852315799849528215190697521326795878198581865541256861853024782819150254730764275725528104300104289219837887366932012283614413451474461747128000467772678557647199237315720324272994119188002073400582591924101206740646735749548474474398039759876887227390816133000332078896481417573843106615614054895556849467209510727972700802520781949360992754621312086453853866334351170902802818104860909469803825152237562381887470051429695486311778977544689805454157659748337618702903271177662179795157553428764234692473791019965121447990222011123171600836185047001895011590071577946722894939607350712394560835008252169430965055605035602868802988631704891140920962009017405030418796935280338360194492299782044954855579012760207849531434388004551924985607600789544058906203042251951755683564201485771644102099142940319511434513133939390952865010161140767821676854082856195963492577342247969171281900872528977422876164785887397931079523809878022126078640440763079684982629368216912608342969695342720493590795794945690642290274966757762669610752599578021484367776151603772114830063866952977944923502153418739121204578334102643504842886110498967371332728304220034586007279092963316223419333654220665794637463778018241317127470145028571176707966423135902300115508683623167864652122996334810126008783401601069961594143379627287044672302562597377911703195466618069046389630933405190799641403406178321594879562558320662663833819160220369572360446261705964814623785230781634382654281075166666729489441662324233731420886402104685945309622502908279831679531002098395619269500514708086749240913745510789710841427239833977682048071255325197040889588376743871103220066058873323916980104568696196781287945054816837909229523485626852004609976224223785504512810021569561282840430270230706515296597768935140469120166035218898134011339112967991442128462183985001187701322761313149810833738440113111195369512620203228158505262165928518652263475286599928544)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [11419370058544647777600341893512515429632558621,11419370058544647777600341893026098067004605982,459410260233473144847779359,2535609509748077056282514605699,1238086335986851560501816903301,309522350535433721157961354,309522645737393087933499019,80808822501,2941491830782053207821417989862,30107896884559181432553,275659882268902548737279722,34535655960183509010155,166172485690399667443894345171471877872,166172891338591740477356867312026044145,3451292824869543969768366474513746049746785767336765185041311106254578,167502525477800362327216208232658159347,9637098301916933686162920990311596737558260852090705430261,9833257731147767460032789409786836313061459459730206508790,9931337445763184346967723619524456100813058763549957048055,10029417160378601233902657829262075888564658067369707587320,9735178016532350573097855200049216525309860155910455969529,11151712112846314364934975364545932863573772029,51428270752460194470841138833448096278333785634624087315105534,51428270716528078985113903903162527241897395746307790622607103,170161873905246702312826574451020056320,766340952447851713413915572088591209443485061670651649,34978161645170424465154,34977837320018503059203,2495990595001978371716375037700,20447115340175244891023090726127365,766340221563206829940380081563350277705153098412377863,36602159508052907968265,93547479546858894642947584843287040158181217978122,1393958759223435822679073894143108028843789,421300393905909553752128196833399811953881856595482883040794003214,9735178016532350573097855200049216525310706947004108097295,10004897231724747012168924276827670941627677098899626772240,9637098301916933686162920990311596737559179709575562250001,78947109289303520757046648752632600488592943322154443182360338,421300393905909553752128196833399811993500774146189320712970454803,21614088794308241611429128098275389867956064408415556722523520875439741121624147117844,37548951419367544214709409324975477672593559157353121157359178688401917718,421300393905909553752128196833399811953844375319903977097843230487,421300393905909553752128196833399811993515284355708318960225863448,169105443620416529006341301410722860356688781131757915667641585810366633362707508055131930,421300393905909553752128196833400785717549405228967633775861647131,23071712962654677660659329064079197128244377094707418776101421812150696212655092942629,249913362429097902845120813522861442855,59462985502663263666100358382996003918502350380898170053019435,2495977296375096620244014647084,89893234766345910418460086647940982112835218097967,24015492190628864552934718363158320,9220250532776832260484232613251653645803465992676845569846,309522645737382096039233336,2416744296976998177245586835258,4090275999424091673941211465531,170161873746790376694110197290277554000,3109834742898240070094595475299,208713946110515726623235480170980624228,2535609513880724259922824284006,170161873994436414613859260551993444207,9817805476541227246130353054205813,766340952224648258785262880118279123141307726812661726,274490611761449387114373332245171980258,290177175950145443086125027,245252951054120384636087392799660197861,3451292826877211064337434188459211259526289321467272394230254360741862,696981374021623993657352540140665047926760,28272990837778113039052260871857858631392654195437825475401918536200275949,2535609512109836815653372151797,37783526058001260562423,1897368297006115378655273389484416942883105432298468128335219272116581284799105016,11419370058544647777600341893512515429632559097,51428270740467474823257836527514744347868940054407870386849787,36602375751213432489980,28272990844371180389693916253491101529787945608114431268947411036553005055]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 414008422477011734621421084721483944481169885883159554336512141512832214009802136048674464955766635857753055916187891959952009061709029138021458114547443416392131170232553451827262553348905071423443670449236706399978883918333900883759215084259017660335793184881709686845423652993213194612422530741824388627982018006401595743339402876219191926219796320399643154829913024677654922650322017453684446121836605656605537991612080087499114503297207874723044822150010073077847489711511659612972438247717333971302196394632101135315252187852330699620601251978706992393244478439815731864485653461509606792831005280134014590168488612557382992299318410037767094094373439177419380150408483631457477167424380860591660998353423082511685783255714350649956599726006135162950893589658181284668656503620722765808354265449858580479513344232915799526533648373241267106508990686524234100751702198104900825850481769464219492829506808667476022988941862576021826220014263335936267850179749512891613007099573589369295525625782716876175548154911865628754344109597611919724475715810958547492524765637258565186158922900211558102440019252009404262260702324459107072056093967770841490673384683056217996832707455836056416213530527059229066682634436139446152025226513401511528029080726125169562893309412646001077001347001773954863301757938546958349105637380259155704876174791156595037295455836140667529056740017864553058228518597074093682029273532200144547849941494237220525927488900096563392698850533318098487501466035888432260167110991926728921878079020393164022101303728622755581749596036761746832986120885374434227338802420999360244647620451603669122609916728788621185135060972729184718900726727990676293357532964507602457854915313490324603687283909376001423551387650803531092965561621511673451400526150401757201752814301788796050316945262781045418973986967394671350259006839626031388287552323681701229807104605206976794870017266781487961277681378489684198267796547239527868921509065335341176607164564958379767776894477547387869919682273668347009009562523648324308587459945661052496736839749935581550022709216223005419876381368757656222751431367958649754416870467025687379992839883942104344860135303383429567240336544701061184051781436765607563922760121983235558991909349107196074643352312687478959731837414619493910462804612725893582361972927680593035605849128021379134985933954259212323937949646440118903618411917839537684325252247314235342130108201857345751782627680039357819456287453624674177159866093770448770716622380289529850915182746354715766273617044702790338757607584949401755546741510957355757617812692057780725364192338137277766972465309910376752078982037044935288807410539792585551472468518980896976506780194401901159206342996413129082466182660127507006975705759997592806074095385667507768390142572806089158165699218397007197760861177902672656964385165411902471763950606984114212057809485169116660441932962557696682182302491625873978580257873311945477795893554477918682231474184939629228452073761795960391130995857526119508046080158830972815442867035860363794841874732252269137089854397763838956999810132854639309678115066925689931450722906525974145729279670507893410575082910870631953206109)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [51428270752460194470911934846705459384181889806228534635251724,421300393905909553752128196833400461129671103126267781567957223484,93547479519597754594102000788112751563801389418685,24340129601038763005572956227258558,295012731564574978445985983,81087938364829725631864089626882394304,5040556491922684325423984145753546039837116610,3070215825937757376390993594564,11419370058544647777600341893512515429632559302,20771713109903975630405836535875783,20771713109903975630405836535417032,20771713109903975630405837610010825,20771713109903975630405836535744714,170161874014230160157786887165835102412,170161873974616078900654718369062996173,170161873796333368364284612903084771534,34683752310534458984656,34093276356190658513105,34093528557769791260883,32322316867520503630036,93547479519628992344438898992909509216087142287574,37783489987423336548567,93547479519597754594102012881798652678742208137432,302267762221753456221341913,233349397223933578924968154,454573966659204268369430747,2535609513880958389928036649180,284125610047548080298379485,280504588657459513487673566,6277865080625611979193046827410296584230948751903418992863,51428270740467475090872238052019655165101236614771099532249312,20771713137713696574006019241265377,170161874024150608384897474182320605411,93547479519619023134470512125338578275422860724452,9817854985674709519345596144863461,20528215268028023045654385540909287,33507134947786305012396238086392041,80427462463830570632266332394844899562,1687995946017542724742188712394883097905388,20642754348195377075969397144863630414634860977997792439867933076001192914583208216813,21371462704820465436749055403578970282282190592451362937258652857014918811806384048366,19797969280835569374275809464404208,2535534549853682736572330985723,421300393905909553752128196833400785697742362533591547802851002621,421300393905909553752128278525097709302419157811425951223010543875,421300393905909553752128196834730094862779774270237139861416495392,1393966067786595449969415388324176676931915,6277865080623471074984222125869222185737135679141651925327,1393966069166017187718198121768747058481489,2179031998089011244711923239250,93547479356267536276549835864039447162568310933844,6277865080623471047760966616703396494159115393054319298974,6277865080623471047760966616703396494159115393052707670431,421300393906053240555386909033585055788060057914102364118609021370,421300393906053240555386909033585055788060057914102364130957314555,11419370061871612455186495020461778010398738941,6277865080625612224224932820226462618622246214201433016831]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 3584788174126311786476106414091046461293312643258493076066645168396162768351088639219274058485596816107862746631575872183421483604894762160436203532523224502479698219844115314669964865377301117847688566310764998961147963706524021177025552042592253479862219617053641438825489341586493251099617892878154552291108709929561215924654454062810259061768617552712602712508451804671744291695282490131012852675364041878236737266996614995041181307407220898055674072420615577050950707614196304255915009544522067861349588763189534036414774905563815622833954240076712519398746157469781937382515330422269699262168256824755731429792532184318667672451123762299804072658756836743727527907333384071821690762020451298719270585047653271668280591110350068314629854633956130117905132987315080507095182840927847381872729758515315728457178654056637247372874373053543279818027041130348882699281135936388928249937226970610460044272042070323424733937320905726958153218240532615223697466855382302077530119394963113245896739306469259630961856775640750821497700819053890459981955591371150405023782692451118588928758351911164368411054807821535275212795144599925580539158591588421338718873207195377407168763841755916174878016395400129082034654985998487619520847064004187370209142861540707555041499415103706699482275634073971040859439013833656158733078259040992580378625959688423334165246219765450267424358628313036113185838905028253410362831756971687737443174055303665464283821716153278720159162606196324631792307120909281302046823203830258858052576400436891343262053087173499983886082414219277695766040519256311825489934904117442361923958714424534177124278697776539247136798858430481633133959647789590076169291343532251278929361516355174412139689133351648519884935736174153461713152884608511441915872849082920211848140238619600802031089068076121808865969694800532944389532824596284579955470246834294071197185480650640047787090221471299501200459248197946028107687868444198114145418548295662565055035847954708980907991097467931873392192880963204552011528993000914210696508515399699200422813879156512426331687751139705819316405384925864667587642632068582452216088217060565785142197450929663217088020330277457631291077299648307429902579940703581679262378097995324631348829287154052874819694855149092995608320490722499008061202769479051038308217653331795303825745917648936758143215509378603170370800710475331313201836378978028692268548991980641201281885769650216546827944010771290603769005207444964231948589584605479273130749607471745710104284087792579266168006039875664086700963306710276729684837616032803756896053392519572724949084399077046510882156071427202858266722710884697809804204375813913961135857038652030087039640784517010967911200378002738359694839184864648134891095088419449771106618276129644998417954789304392056655300627162648087694333765101682184647094571866060301995699421134112240916844014674015822194837848726897705739949883342330698717531622631983608906205360947340366471692261271458557611506951127791298138846357150734640294422599245121715222847977039731877)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20771713137713697150479966489528953,766340952224544805634883620203051329853407640753523367,309522350373323933029911208,11419359170842272489374579214503609229007833771,40641526692552807558771732460136974097396745094338812108180753392574188210,13381775706440951060023480743153557737997421235,2535609513880147728799359814324,30831758495045854556423833685248694,309518217960325056939215543,499301269460948690666638008,2535609513880147702404637838009,5040556491926010680226363051236885457994828474,9817805478960702360943495173950142,309522645683327904588483263,16514582952215702800265540592863652736923307919455457720301710838491451110314821831364,6277865080623471047760967184670302236393383958199572089544,92085308756485661762479466359753868824416380963536,93547479519597754594102020135353426238135040985825,766340952224544808293420929597529861521651724095048506,6277865080624363137463258502779343104439140099747512830784,93547479519597754594102020136829417978805077396289,85080734004733910303086432145050848073,280503998127444381971794764,36602375933722696141646,766340952224544808958197196677591765981392344545217384,766340952224648258785668538240476070618560149937965936,766340952224544805634883620203052953473130901855259506,51428270752460193757113842653321550640383789576843394824260545,766340952224544808958034927489986321981827778338343878,766340952224544808958034927491197609236885421468404687,4697656368269838692589651192769739754235741612887187584410228461884526680797849790715858294968112704864570338,28272990837787554364056569941220765433051029974539247311665495600413789183]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3165557243984659102385113216194191061151518782605588221826064247557605844717689824805676080136626347902708240799501178396633074960312427709112721637368722291920332560856525706896856390972164883251115207951062362538175530771431807316733243972439555136724179866979124909447499203415232285419502426791212187421888424852455211419541719456973743581434248465629589142845327466678724961515845738105331754068925885149546098034366747183523517225360743030471640288192771176835719722412081259616589494199566548304588425568454517143405584400862758446538433036770957427712245110667514170280420037859223831169409577831266972438816572997579311436139639927818697954891009326173146545143219177265909566036282486863538036842427704217650101714233888807586981727199062191075614775984838704819222322099009252662502901333437038669467491395867568301613629488338882814501019153684040255554275545117909547743010210029298771425254531370736232271548771664895679951339987484723756616110914885728847074905775495603000078482400657620004133244644736048553945643576980023441492084715426954263265504727262881608183277875268171920745144775529116299051829574518406387741520207776058110481702661710836148747111202640092445275408361717140408341221249883566005235515634945652065375630169251488053297845344836780269321409721665161434167118977685178009394479220987848685605744400034341085026882438166890473341741004044044296280817576474218771993259840554599760215590344773505878856602372309836870450581633373748584675630474346405068523646119034160658129557760203645548641853292304784855326026037952189467840804705071558961165145140361191952607102664867385964268910280301896124432114594771925855842638198397545605147962177870442722745685518703468104642950408424489805489836597147391331758162554414110960570469967254351386998461177778239069832575769919966582486593612783125751355456603494678321893997751464679119006115572460634982127046170109288537938668425200948741936363040899336150815551016011605385735630133854931630046747699957599148745493480609974567215765863568255869230007126023500906988700725075871565238082503918521108083863365039687797752150935717305193994175048378301195297706464991712420077339677650291924225322323827250620049983886406301780504897050377142904562300599601055185425179516081244040420082608482863741491967537574470514440673920325385197315880088674774441529901592235506606583167512013380452686912196518995510137195974617243751958780683451558923005186409115489052750017926053842928282669248952248928465762360230073254827334382757812274285339512230005213081184305843285854762197774376750188847816745783299131436813059960340784889978977892678189221360369449433785031752400250769706135845794529008820918354750978987627796355565526837008742151585489404069698239557535488331276479809443940504279720605876283837610679135562247524565968672101524669689167653234516696810384288590374910346295355905010650881749625826938277143397710782905931636846677207811864)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2416750341606096287780224257048,33059375960545186335776,93547479519597754999760122984617470903262402825252,17282643437326081178198831935147046,19311171596153290128352622249692201,231612340943129318683505052427296990098030012475346696460854796811442797988906,170161711646013400037446139643446578221,421300393905954459121221350636247722907311446160931410033178823730,421300393905909553752128278529085393091695035778169409688143907896,2047347426366466429169462990586699199204412,766340952224746274065290518498893343234314247549471807,28272990837778113039052260871947132412854035778607041431428699787279780941,298638475717465376837389497,249914984863380853516585589860637363386,6277865080625879631696224864441180161735490716916837502282,51428270740487205942855472760030753254655894731074407568756169,51428270740467475001669257257815706105682740985264423486934500,231612340943167168703262976572388512660781543655318737489938831097361451437567]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 133374341516023366064047423966218260643835443761739070685105311286990096733139581019386456001176815456537652850013236224663670816285159667273341545941284111449241283281871845139942423774844129751548746581170991731296338304951966860451679571873795193360444574602415152208747746994073462061140894495838827401216706514838121457787552322491881110679269429134296300789904949949213260706710665161295434210059025903013949245707710326716153938207882839714923080533316696550728580118153800979974764346051779327798533287780463784661849736424824235798005269214155306700215645254704747606091881636873788112229975936284436711732532391661578752658712921744573779425161226846596411668504829181840054377348211169293120239087370070968646935886451469699191607749705680426263542310450365350594873329166217093422391165129278056992591301093802845239366049956752433927292203178562558319813072422559205626010824380840515871777447797829126773375236264070388328324513678907716213337009970452800895910035382769029212881758885141454448206479344269552463741439399984642150190751871442134596517274877774821847228424773570445654245537638272446141492111237194433412748489937446072235625605225082373996435354398075266682723644196190828461005890358822500713987635098227770787342156500432531256503360806861038096719477734672627631123264885180047288943253582669097619473124960271363225829181904699570871063800811337011912863644426724083764528400997543813768932299091684973146714909456767648773910259110869467432452273800624995375568160499135739658261297948247977018766570127506673455727648984107815599203448179160804073110696338976045990674713960451018736493458947525591531930356645087396044360563151396473139385369445695819754793808880989564032302824948362085882068360457402435755651497493086478651617791284727112106001544194677597800374163256520614716114169172039980092134722203065713721824462338788568163433749018478788526119737062001084831735647044241637570510205076103817504672843480118882929160178054012868231846187855855875951342752346673075665334302882697028755669939359144008168227396795345649424800332326816689861493194710360027711443057265016127478662883744373519237752510445497786426287022855932200667707684379287476631653097721324975982227722465195574499733729293857834733332984797330664106656481553120279341297867629180680748570840710381485418702731304467638067817751769588749345964887695058490177826497932750614517351062988917073370101219431106417294047879500750226297040333512435888120381186741773371424984730665896937316859801402731903419552498469074952008031607673661628324286120225022403114267004233170899020303067034423555006890297602875505568442503622899434649192081476707467519918223676867609989172521976108701668708508831953685445353400605755622089045426430133757039590704632883646648345193480126205280321174233148900670723323868949126146739113)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [6277865080625879631696224702152191559406237149789356281395,766340952224740815589065375387599586288997764431597109,2535573241531181121590287453751,766340952224544805634883689534949003465976055078833723,33208120983173028793917,3451292826877211064337434188459211258552337453182302220975294642277951,20771713131669510323904621001330243,231612340943129318683505052427296990098034666477123675015350257043117238177348,257529684611763422144417351,766340952224768054795553968684045171743587157296270920,309522350535418324773162570,51428270740486109459788328152384457269018987286879328511184461,766340952224653703303620402894305205850259309176016604,766340952447851736676297934277301211247977575996968701,51428270740472956435695965653838823439845346450757618958585649,15543241093599876234984263082317492879160138565098474884498043244981327224075303243589,51428270740480995631463273657317015299991410129941299017273223,51428270755453349690382930239764264974695863665346095108312969,766340952224544805634883590484024954445503724591533993,766340952224544805634883590484024954661797452984373175,6277865080623471047760966373294681462379743971159300657104,11419370061871287580102482339009412311968141266,421300393905909553752128196850680830693337172995574237471775150063,8544987155381333867311864440312114330661524823940370593680230263094234364323988409126947843231732,13842760991169041698541339248508997752662597956847330061568267185508408185881833000959]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1577665480122971971272390602739806620165429000668650003518478453557843562394837037389575442743605717943284293965780495598605830635055576023905761469499370733433974264551484148416739834600094937403174761122323417945980875412716324354453132334448361996856797461400411454506780748558205441767390236558741352569218672034653735905862401934001947696213225498223054667820169010086760514896028626897692300375658223461468149777633291980248507964579789878219156647080498537390008654981454336986057225393242278158446561394581078785915978119362854129122630670989412358524495513519127028335543806000845857175097131884321418107362018376652415947165319815783134775219958369527199492699343408045248147727902679475734975088077640682926254786084174413010761053950920137165318811382378350194025639734635972755462745637917360046619063742404230018165217534258672193613429097398255064062453412803713016759224992793345731487079071993349889302310315833621318392662052609129969061306518675333020603177096549895448771511624449615245816144645460167937534926982897899096416318080402544477202779226647751752299780457249535316756640290139120825933215329182774844398491553211511040375406747012931419412654421400934689060506244551647522998412484790601962486735721852665361788208629284868653701161504548890970666470182576436101685766745632532664008665569952868271958622854875418090544456811292358331090047464162375937284598856450114467122306012690858845032514568320177538743262229421960250196282792471828355754185438696164415578669047883907476211878446702753837555913057063952960338970079322286169946586126638212841134892251889172066788306555481380843779704753594647571554683270223150655862721790305455105302551020354175612082616873936777568309259779678313003770419815425410067524603378519195210304728741805959972933362257575877154615842155019591966377157224517668550654912350006019082023453100798856952803101162030632407612985238132002142366002561965909381648299407414774987977314666766238751331915105245472612887091287523744308215362348776980657742078568046083155119001801232216997676790122737756333660405916240948624971796925483041187216999448684781574300661282952006552827042302864502782025647852827061551575308461251647105273153150540742745314178040384678399524641097369695604240618646125835609903322963546430601624973721479317124093339799489515037184278019366102152149450475060012091503352588097235656585507166206182645493457388014571056645887331420014079171794442600819475890828692229784888389292987957781017346124548144205486159040351523111707883420747852740172300084090489112483435321858091623428010316395386592504561732742765262697064184458774754873650215721377631156363574668147961118034826824372119659950385261130635514840625023121448873404920350976787597520258806153130754805948822472938691695898030793005942506491894204564683817089618146889128258619560155081756856028413)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [93547479519597754594102000791506952446960097579050,6277865082452801459537949986386685519474594258764682743855,6277865082452801475876822538924771730004829103046004559920,6277865080625879784156018011727579668056886919382959902771,51428270740486109459788328152384457269018987449008915096522805,51428270740471859818813461483881316454526518988386207132274821,766340952224740815589227644587291927247423992034480263,25557103902333738253865460967067793,406213244093423620266152159,516739859269599164711483581159535735578112115980842225932166746526,28272990837787153340623433962904103688705962856642048819235936799089447344,3451292826878314494051932871131299103904280048733530725901908181471674,51428270740478801951569004535591002207748876394700543826317758,516739859269599164711483581159535735578112115980788176139568533979,3451292827682028850178957504082387698128576381626365031110392776446434,3451292826878314616775321528674827981882267797312277560598185708868074,18214418232913658190576956606067597927903485921206726850814779827615308799964068794862,495348300024423502605853023612457576241153297736183262120748241407]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1169634500673601207525651522700220994950618331815522158585252237769639984586310561169080666171847457361360700427964608175416289689847005588846450266168658594651401477822258355434540801431984755701294482364215665608088045722870780201030156119026442931812260083542327902430299674996580971788778606817681556893791160702266030034232836450770678631963766332713366897764668176139730601957439492386065734949061839488615090403118805082228689578203959848647556328444946072547094880117306552756762126351831299955334348524134694010780757810487901895800250244259577320117261758868306067088229028108819316518157247468187027073015813589623613154779946876745261191209909899211558991332463274132206597567282608676771287234911606048414357165448590070444013775658043759873145825723948451034016647112915128463385684620381516393306977429420509580706058383984359079165773852972696391053603529503727839289627406603983908103369598913346491438235208388688689761567805206657763775196279745799480951139340743697613171028199885602623291027135309380855407378934988977836926366325955440796011283058169925620352801098420896799296042511772330964149760059543724804786595770670068667678980655423082188898519304172733035006757069960438760300276059622875093501352655783859254616546218201025820767451753878395855665149407790458678647761933026846940567294976104817167818951403799812403728522161682967488603643514783485715560067683312350966876334783637342143695847708568245947094082183375705545997717960684563284982984016797401333562379270045942264521193442503536486619727941028258188644404696422667173093107525849654463784664559869181358164307480467713339191440974858404808105947093363676133525706701204783001828855201532287817840558228691420628709194984642710678536540260311300395075550284019872599638199948637187749294755927028494637503860797731601471505026431397442504454623053108011652426026913597217833885536117444628088828969069037334704326976664833832818977222420392853692058847990687047812697482063301373907189472426242039184988615411183608787127729534120728584373838241451800460653482149134202598636002452704801306507497235356213020803700295722510911122558701800595345367596781740507337070812140233908338345291295226079320052694474413023970080581810986881988308530992236033910064442306732492776381276691762822136717209413171715919606714296035103782450893862153396617963687321418501779743532629763839659513243407378477561246642009650855765870293398202344615244798503622551820067192849039881819617284207355747525614966944755041970895886726138099442051958542435526295059420379871333065748806669939504798389725762636482640436650576499249769446424348633004461306375949552689329042287467883792147507452717562411322777169215542804616118636058534803399774797129087508385535304223596875114333383456417653267226230761393838976397320001924699002511557821)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [421300394004153913106022835163437150670827595489088214806162035352,25680894418056071533277,28558900489821458297999870747529950,766340952224544805634883590455010734991046353866183626,224885883342618137898243020,34236113172908073596740726511082505463394098666692749179287045299229742031,309522645683349901532943314,6277865080625299943008101644568977739741662859897977164756,766340952224822483357126400623666499671398289105474518,6277865080625121537043856566293983850012904039255669199831,71786506460147886157128891323620053976,43403303839786217622860285346992666609570659137231076777467383302291641307,459410703171459715525694431,766340952224653703303539273255890599168563520170873824,23071712962654677660659329064079197138841289815975798067630857487346015568521598850019,16876945707096785960011804034159588,28485141916205460673509,2416744297419774144188091257830,421300393906038277703229737691833837168989059097560713812376277996,2179007819572186580172700570605,36602538098514862855150,170161873885489234136442895956839027695,170161873736906202439910272478997959664,6277865082087425930407220934940964183279251560161095373809,299848877636891670451114994,1393966069652686079484299559840963915994099,421300394004153912009539599210860750052857746152072801286239278068,766340952403250252263358926395554246738617407194780661,11419370058544647777600341893512515429632562166,766340221563206821964687469434982513590424511001842679,6277865082087426001203234192304070031383423164608415519736,6277865082087426120992599154620935867894726925388672127993,170161873885489234579164753725868266490,11419359170842272370527497968508797301361660923,6277865082087426066520167784663869053533261108972353213436,93547479546858231976269008814249700185460718851071]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 65474385559853922263834095537189403797583847466796024884804503264853759448385876520950969328028108410271286679571094783767010559172040189318242076812645328507646163952199458159745942643522200662624120637907327885715771556505666829374410742015260752184982449245486557625251004800205145134351034257730246525837685675835376089350475628945865939288102946651539402126677318845699451999732444377116186118553493395418086529104295286449664760247666836456008586832148894121833336718216825584147218447909841571198176060732951511801152164259890743259348187975574001461398363539130759189356137759548433692071498262657512857744110433545425199306155519590165708687254001414717219753309640448572961639187943302405046820539863007893740596130777199941018588157952789627343902977308908879036360998472667256828482181143585003506083230930525457737055312037296407731468858544829549670020383163440435742346142868075649646821854133856396106749351842861045442370782315607516923996693585583800524501923522399477583869161262503223095472450354668717876328544122035213129545197947839670529875781862006813193203722752218116121405884670878879226182686787663110272426701635832566619752918501372164648570049312473043411258555696773034973252859278365545162599237876646009238638550728932587871537611790847428318046948016255443046453169946261832869660141464224750881060771265524441869727223537028440698249419460089186861175340579619582204716553724542406081053866786121981590940819016625360795376783128040791625903984463719326457881875018414791147656852446684562399450700310843898119111908631720494569805839386547420241145188295355664357770183428263245043002811219945381469439347798133549410816788109214639775683641621374298318467048735017556258947249640558386812065447737031169019427473500641223061435019304131886670786911261541664656012242734172786520890919083580056118681688318336405722364117411858242138756643069027843366044357080465547933802941561993248464240632269901124626585776220302290147797324189629067922848793713449149546149308179066264510250613435378742780986837257260980435093684724811676920261366314320101306960514785768856056600078223991018532085541325258308673258913296564590462786388258880006721344570683281336864888381485106876220840728027753226545182562927781374423184564304723877435831977907127651947793378930843442654079646327160124746988169848664237358921992637251544028202877574869143388511816218374995373713978135666430104476639089268036538822474063435595277741364868464318341652033028842261085272830071744055478003377116437580527038195341118585918481517747663510508920070654692638453288465563151617522836855435870342609427450042723783876974282413203811082742456651847275336673516300791474235332534344790988365363981092942123187318421464361175707429435225533633647623594097113292620837851572970005669228638636684444950025767313228288810849729267355226322085695810400035505431899108625882031468679141353086989496758420387096437293845607896604347220)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [421300394028673824585002482358483111534491042471515922073551524918,421300394004153911644387371562003025419720548400740041808277296222,1897368297448150716875262062052572151649452633800362502977976999896382572049716390,3451292827882896096728211474670738171796408387349651949000508111246600,28272990846016684799877586689271864544254006398634078249771947749751379222,1897368297558605624949582669003665575438588890088353025172658783937609920510743848,3451292826877211064337434188459213254260837785304007939091432895468884,2535609508862633312157152367962,6277865082452801236286796366549739188794281480510161868165,11419370058544647777600341893080169865404994992,1043089252608896924694044809722924467300231114332769896185803304785027740520505188419541718510,1372183339380597319097832851259076882781683,1897368297448150683955930163574680254072199960285020136305383664111111807130064382,24502270023533175672696996947777023]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 3220682152488562438501766150843835880792936808103596489431301666432437613500021509092302791368409343053879051296789526746157134279859572313520308048835374085239903895076026633392334253227228086921545022033105713538636222395713127194176882522855674901321590028554019990241376044393636792458717279078285957040181832340705435855881041848850024499793245189767383284437170724359735358847891339054241118831484276565128429043827737668745321244852301747425236395019501514364483743688004428380266495295757779262721879711882723936587846467149053840772851310889417541644800754114372594047326502237711661850718652037410676792764734171079067121256833502034769044704707946788995968507791085695015984805595254616339988311002986613867725978007642121097087887399154232020248068225117373407147212559117156221063274505307995640007177265023262015486940311812879194997339623987804754395409757417163134419497297269014485506413384445406318938269949560912000073627943927539233334508498403613971243069990750402062331537370911604063981388002343298578273672960089530163889100010153800212264287102453207295270901645563956828630886664969795783807073444313538976436806999661622854644639700389154802417602892356164640069714844204568918867885982455213985425868491690851626627990214876745409824555834806842102264836792316611604178392244950361991752832970606305836644012612464783396618488734481503047281760475433321587730163073609695066762684094180151785225100441718217169835343794966061020408896571643423502097843625871601977646753913455973214586632604683429146676067192492685464204765617746113627918794326860864902501489710991145318924358351207302077747227700617606861129629804864165379641939933562579435240871365092595886621304222738453041693704720726799516168849082088017984088394551843753995160301770231958847079025915164022650587353845533722859605489120107776922381216182411593494206493235172219769609989811223894428028541815574401728478572111876149942224008965094233886884620309306076396876090242848045109379884256764737009759849588470923367467114492177714426330574378369992786368405514057350941581490545951210498558921681339797381273267557595894160862718092021641461298171696387204179540058760735712672445741378860842235085380620831255466668288032276476332969390562684238442732680089152661956429894871812399260458738657921532964857828532716893321348244489852654482010137365673095160897249363400334956668011125615476166633074622466114255534536460024154057820143955789466503523929485614757744859540186461355953600944518187033013346377383732363528995661965889558720573951815948428643462913562302333526392584907229912940722345408440422349759481993233884092469272572713445654193579029465561822949169581790729305907643290207677130965516980523308114115232453089378239596690013195536897380056297722222973086148002693)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [233348511491934867213834079,93547479541412383254489831106493900011604824283131,1328616568432916884404522334725392241448958,766340952224544805634883590490072978104923952363853823]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 122278662893150149335341779483642472487916089381027656103381951501576212045923636407021709759173594339739369485077914801955483260749932807474185713934371359184205667681453582746392725550135762717546280016130085848992162257636587525728089623479876091573741843279916941143189054702410404786122153319785930209801050185943949786411531118246578856136322033244803107865667241867077188061589132845902013117114860087944761625941050000308307167153213130739168110676757390252285589006749240170655466034561909428949788445584731005748536470176109088894038901664029324331239318678096471372562283356137664036867310111474592183292192670946802316715752356796745971039556543554244502971944135127374966875740995352140094951277567963654678652945350590578018924360682239407073112719008107204782985557909317501380949033772593301814345229604822719550523060645657025259515716608938442144995296344890863507116581355683354411178057918751476641891280380134279862700091071659368744083733627348654521950051509589978492123229616440916702594841654244501231836706810170337386048812096411560663957279104786533611520899231205385363882918172604102334497412514962026093085331589717721074674791071384860750736597646142213478888125063261133502306667435756121162813561444017289102001448895101476594176302634912329036419300998963029269330273622744355992673371508715593691397640934814719272859746178961830788440081765972435253091910653458763450556864664153311998806435955836871537433124246704526694216225807374901440481055116174968995763827639126740349059906777306875392338582629866592171378865223656679955168100197623469174754264314184435947263868244065322508659093855244633919241882529560402561550667009642273134437721124898503197511716805874020528655385713144127209532752883778209788643965043351025363873679636601378056639015058357025054166895613220817550101152285275376674192213285764744300286945916459569851848477868508192260333050073437693226622927990758862938550141015878228372958706189101996691935989026911055671106773439162298684288773448192807841715555539196469571923023893029272039190132637214602116723486281751461951147485051431160714710933659491279394802277792045938388472014159905552868463429259380348201333979682261543702352464432125314276744080298574041984611499776868855919016926802700613870928286801996540380236136319872796738544122460035395819737010431890284983216920084547047519535115012007709458154680302141001169641647977075689727097570820063210611360588040218496339930143896181285615137309573429951051490622264991976933517339602894684344107135047488951895414925450319717628074030832378799505324749106027921779345225630319722247192958716533982194266518624714434371259689097605819587452583191892878792386695674955805262836275217059736)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1393966071599688449414104234988537361717542]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 295 s36 22528 (Replay.Compact.unpack 295 22528 4172075122130233341994988131603753783295086257116571258840424522522689833384671058345852770258020916676047960039166658235534660633305607827844978162428173435611688352012204757811647503960370823507416533028265493743269003681809188709018925554884865530882334324444076946124520070031512050823497665670877897026692965905700196346474466622639693791666766214187093060222742379761179509582086972586822445235917557303819117605807995820067714563921456037489608143139272199847962782836915995108753036453971128778655672009984978154256286060684523896002674031907753900369259102173818323588720952029291692860822263210714577055027883098714283782718855157070138463590369899003659954387743093683762536928872206604666565987798093487250225032621637302376422892661374800323959146883735096750550019048703276116649925555388714753624853387128589695775606113470197365238048050161965562255827256542478185929989096732839568748773644852319445234728061810286221541149739020888410980221876539358487591814023623293670440186116957771813449748690354971373486389120045047191420763487216801148237431162876688272548404599589461718661567125210197085130954305471169966449266425582283912537146317207022474773316045089017972312077685337390132454908862621693843461291725116756676132956768229906584462547452141577604325667307959202371421306821874033136352698576709445727198966911141788233430149700068478449897787084958767698534007619645943956294798151590843346574858005203113014528486665265857166063127628954195420211017928790458739804535996492637751934304183182636958694752282879045015572379785017050559600222201)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 174140446704557559536293200117971356599529074240065033301651208774537361489920 := by
  have h := step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))) 22822
  rw [show get s37 22822 = 174140446704557559536293200117971356599529074240065033301651208774537361489920 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit3 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 79 = true := by
    have eq : assign z 79 = true ↔ Seen z 14 1 := cell (x:=14) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 124 = false := by
    have eq : assign z 124 = true ↔ Seen z 59 1 := cell (x:=59) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 56 = true := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 127 = true := by
    have eq : assign z 127 = true ↔ Seen z 62 1 := cell (x:=62) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (174140446704557559536293200117971356599529074240065033301651208774537361489920 : Nat).testBit i → i=55 ∨ i=113 ∨ i=126 ∨ i=159 ∨ i=181 ∨ i=182 ∨ i=193 ∨ i=248 ∨ i=255 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (174140446704557559536293200117971356599529074240065033301651208774537361489920 : Nat) < 2^k := lt_of_lt_of_le (show (174140446704557559536293200117971356599529074240065033301651208774537361489920 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (174140446704557559536293200117971356599529074240065033301651208774537361489920 : Nat).testBit i.val → i.val=55 ∨ i.val=113 ∨ i.val=126 ∨ i.val=159 ∨ i.val=181 ∨ i.val=182 ∨ i.val=193 ∨ i.val=248 ∨ i.val=255 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
