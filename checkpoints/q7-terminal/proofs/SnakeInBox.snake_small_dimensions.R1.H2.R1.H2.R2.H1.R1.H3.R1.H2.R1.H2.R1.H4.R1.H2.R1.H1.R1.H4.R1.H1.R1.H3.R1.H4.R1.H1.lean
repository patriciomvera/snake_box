import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1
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
def trieLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 10939949187) (leaf 58638879653990817760051331)) (.fork (leaf 20342374440963) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))))) (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 7379382255801213173892) (.fork (leaf 7379454313395251101828) (leaf 41233498071043))) (.fork (leaf 111609893707907) (.fork (leaf 111610027925635) (leaf 111610833232003)))))))
def trieLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 111611906973827) (leaf 86321394720901)) (.fork (leaf 95118293049477) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 7527046280383705464964) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 114908697059469))))) (.fork (.fork (.fork (leaf 97316511015049) (leaf 114908697059465)) (.fork (leaf 114909770817679) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080)))) (.fork (.fork (leaf 7674638247921714299016) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312))) (.fork (leaf 7674638256168252833928) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 83023128322179) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46732801122323))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 46732801155093) (.fork (leaf 46732801122309) (leaf 86321931657363)))) (.fork (.fork (leaf 99516071190675) (.fork (leaf 117108257235091) (leaf 117108525670547))) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077)))))))
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 117108525670533)) (.fork (leaf 1237015) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (leaf 118209782161559) (leaf 100615985488019)) (.fork (leaf 118209782145171) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))) (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 101715094462613) (.fork (leaf 101715631349911) (leaf 101715094462601)))) (.fork (.fork (leaf 119309428007063) (leaf 101715094446217)) (.fork (leaf 101715631349897) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)))))) (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161560200)) (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 85232590831888008332066826)))) (.fork (.fork (leaf 87421711769747) (leaf 102815008792731)) (.fork (leaf 102814874558611) (.fork (leaf 120407060603027) (leaf 120409073885339))))) (.fork (.fork (.fork (leaf 102815008776339) (leaf 120409073901723)) (.fork (leaf 120409073868947) (.fork (leaf 1286173) (leaf 103914654638235)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 121508719730843))) (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615890572) (leaf 1302559)))))))
def trieLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122606352326807) (leaf 122606218076311)) (.fork (leaf 122606218076303) (.fork (leaf 122606218043535) (leaf 7010483411371519295630)))) (.fork (.fork (leaf 1318945) (leaf 53328528793625)) (.fork (leaf 88521357631641) (.fork (leaf 88521223381137) (leaf 8265006124671624741008))))) (.fork (.fork (.fork (leaf 1335331) (leaf 23641983311875)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 124805644050563)))) (.fork (.fork (leaf 94019452690563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 8338730055520019054755) (.fork (leaf 1351717) (leaf 29139809902627)))))) (.fork (.fork (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528894341157) (leaf 55528894275589)) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211))))) (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 99517413499013) (leaf 125905692565637))) (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412526040113757855876)))))))
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 100616656707747)) (.fork (leaf 100617059377319) (.fork (leaf 127005875314855) (leaf 100617059360931)))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 101716168335525)) (.fork (leaf 92919941079177) (.fork (leaf 101716705222823) (leaf 101716168335497)))) (.fork (.fork (leaf 128105521160359) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)))))) (.fork (.fork (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (.fork (leaf 96218878664867) (leaf 102816082665643)))) (.fork (.fork (leaf 129204361732267) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019))))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913990596238000266) (.fork (leaf 8633913991695749628042) (leaf 1417261)))) (.fork (.fork (leaf 103915460059301) (.fork (leaf 8707709976289488486564) (leaf 8707655931444491223180))) (.fork (leaf 8707709976289488486540) (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)))))))
def trieLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 97318524510375)) (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 7010555477762724118670)))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (.fork (leaf 1450033) (leaf 97318524526761))))) (.fork (.fork (.fork (leaf 132503030849709) (leaf 132503030849705)) (.fork (leaf 132503030849681) (.fork (leaf 132503030833321) (leaf 7084346957107568115856)))) (.fork (.fork (leaf 63225878454323) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945683)))))) (.fork (.fork (.fork (.fork (leaf 133603213631667) (leaf 133602945163427)) (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (leaf 1482805) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 9002857885867424759972)) (.fork (leaf 9002857885867424759956) (.fork (leaf 9002839869819446395028) (leaf 101717107859607)))) (.fork (.fork (leaf 7010591510958326464662) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))))
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (.fork (leaf 101717107974313) (leaf 101717107974297)))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 9150449853405299277976) (leaf 1531963))))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)) (.fork (leaf 94905178115550791936065562) (.fork (leaf 103916399583387) (leaf 7010609527555859234970)))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224227823600260169882) (leaf 1548349)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860085)) (.fork (leaf 68723570860077) (.fork (leaf 68723570810925) (leaf 103916399665325)))) (.fork (.fork (leaf 103916399665309) (leaf 103916399599773)) (.fork (leaf 139100906021021) (.fork (leaf 34638576082975) (leaf 105015911309471))))) (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479)))) (.fork (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (leaf 1613893) (.fork (leaf 117111747322053) (leaf 125907840344261)))))))
def trieLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 117111747289221)))) (.fork (.fork (leaf 125907840311429) (leaf 125908377182341)) (.fork (leaf 7822338331541218279556) (.fork (leaf 8412634141899923931268) (leaf 8412670170696942895236))))) (.fork (.fork (.fork (leaf 70) (leaf 198)) (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375)))) (.fork (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745223)))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 119311039013063)))) (.fork (.fork (leaf 114912455614601) (leaf 128107668906183)) (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))))) (.fork (.fork (.fork (leaf 74) (leaf 202)) (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603)))) (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 59929625469003)))))))
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 114912724082885) (leaf 121510062301387)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130306960629963)))) (.fork (.fork (leaf 121509793849485) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (.fork (leaf 1712209) (leaf 132505178579145))))) (.fork (.fork (.fork (leaf 132505178579089) (leaf 132505178546321)) (.fork (leaf 8265082710607389065360) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 121510599237829) (.fork (leaf 134704738771141) (leaf 134705007206597)))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))))) (.fork (.fork (.fork (leaf 9003002018649834291348) (leaf 119311441748167)) (.fork (leaf 122610110881991) (.fork (leaf 135804250415303) (leaf 119311441649815)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 66526426882133)))))))
def trieRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66526963769431) (leaf 66526426882073)) (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737)))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (.fork (leaf 119311441764505) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (.fork (leaf 9150593986187843240088) (leaf 9150593986187843141784)))) (.fork (.fork (leaf 9150593986187708924056) (.fork (leaf 51133398212635) (leaf 122610379350219))) (.fork (leaf 121510733439179) (.fork (leaf 122610245066955) (leaf 122610245001371)))))) (.fork (.fork (.fork (.fork (leaf 120410684874907) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (.fork (leaf 68725987057755) (leaf 68725718605909)))) (.fork (.fork (leaf 68725987057749) (leaf 68725987057741)) (.fork (leaf 68725718556749) (.fork (leaf 105180088500219139439820828) (leaf 121510733455517))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 9298167940976811344076)) (.fork (leaf 1826911) (.fork (leaf 140202699612375) (leaf 140202699612319)))) (.fork (.fork (leaf 140202699579551) (.fork (leaf 8265145767599913156766) (leaf 106390194929471084095537232))) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471083827036192) (leaf 133606166798563)))))))
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435217571) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705812644037) (leaf 134706081079493)) (.fork (leaf 134706081079461) (.fork (leaf 134705543946405) (leaf 9003074085041039229124)))) (.fork (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)) (.fork (leaf 9003056068993060733092) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))))) (.fork (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 9076870068535266394278)))) (.fork (.fork (leaf 66527500755045) (leaf 66527500754985)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 66527500509225))))) (.fork (.fork (.fork (leaf 132506789404901) (leaf 132506789404841)) (.fork (leaf 136904835915945) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (leaf 136905372803241) (.fork (leaf 132506789159081) (leaf 136904835670185))) (.fork (leaf 9150634525732254580904) (.fork (leaf 1925227) (leaf 59930564976683)))))))
def trieRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 130307900334283) (leaf 130307900137643)) (.fork (leaf 131407411962059) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 68726792478821)) (.fork (leaf 68726792478765) (.fork (leaf 68726792429645) (leaf 68726792429613))))) (.fork (.fork (.fork (leaf 68726792233005) (leaf 110016382146554406048989228)) (.fork (leaf 132507057873125) (.fork (leaf 132507057873069) (leaf 130307900350637)))) (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 132507057627309) (.fork (leaf 9298240007368016167116) (leaf 9298226494919463764140)))))) (.fork (.fork (.fork (.fork (leaf 140203907735787) (leaf 132507192090799)) (.fork (leaf 140203907735783) (.fork (leaf 140203907735727) (leaf 140203773485231)))) (.fork (.fork (leaf 9372022478413690945710) (leaf 141303419363565)) (.fork (leaf 141303419363561) (.fork (leaf 141303419363537) (leaf 141303419363505))))) (.fork (.fork (.fork (leaf 141303419347153) (leaf 141303419314385)) (.fork (leaf 141303419117745) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995)))))))
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403)))) (.fork (.fork (leaf 7718330419) (leaf 7718199347)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (.fork (leaf 16309313715) (leaf 16309182643)))))) (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (leaf 2007157)) (.fork (leaf 68727597867123) (.fork (leaf 66528306159717) (leaf 66528306159701)))) (.fork (.fork (leaf 66528306159669) (leaf 68727329415269)) (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571701))))) (.fork (.fork (.fork (leaf 64329148440629) (leaf 139104664576213)) (.fork (leaf 134706483732693) (.fork (leaf 134706483732661) (leaf 134706483601589)))) (.fork (.fork (leaf 9298276040562678857908) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 136905775538359) (.fork (leaf 140204310421719) (leaf 140204310421687)))))))
def trieRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))))) (.fork (.fork (.fork (leaf 67627683373115) (leaf 140204578857195)) (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147)))) (.fork (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419772))) (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)))))) (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304358887647)) (.fork (leaf 9408965512754617893054) (.fork (leaf 2105473) (leaf 70926889590881)))) (.fork (.fork (leaf 141304359002353) (leaf 141304358969585)) (.fork (leaf 9482770506747171569856) (.fork (leaf 9482761497348356702400) (leaf 3187075))))) (.fork (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3514795))) (.fork (leaf 3547567) (.fork (leaf 3490073) (leaf 3244315)))))))
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3522857) (.fork (leaf 3326251) (leaf 3375413)))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (.fork (leaf 3506485) (leaf 3522869))))) (.fork (.fork (.fork (leaf 3359035) (leaf 3391803)) (.fork (leaf 3522875) (.fork (leaf 3350935) (leaf 3211591)))) (.fork (.fork (leaf 3227975) (leaf 3342663)) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))))) (.fork (.fork (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133)))) (.fork (.fork (leaf 3178845) (leaf 3318163)) (.fork (leaf 3408225) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (leaf 3309933)) (.fork (leaf 3482023) (.fork (leaf 3252619) (leaf 3408249)))) (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (leaf 3539321) (.fork (leaf 3219847) (leaf 3375485)))))))
def trieRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391869) (leaf 3416479)) (.fork (leaf 3441021) (.fork (leaf 3506557) (leaf 3539325)))) (.fork (.fork (leaf 3383707) (leaf 67)) (.fork (leaf 195) (.fork (leaf 11678048302) (leaf 12885426183))))) (.fork (.fork (.fork (leaf 12886007872) (leaf 15033171975)) (.fork (leaf 11678081070) (.fork (leaf 12885426187) (leaf 12886040640)))) (.fork (.fork (leaf 105563317338136) (.fork (leaf 123155503644696) (leaf 136349643374616))) (.fork (leaf 105563719991326) (.fork (leaf 105564659515436) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 125355869110316) (leaf 138550008840236)) (.fork (leaf 105564793733166) (.fork (leaf 105565599039546) (leaf 12885549120)))) (.fork (.fork (leaf 13893107776) (leaf 116561118134336)) (.fork (leaf 123158187999296) (.fork (leaf 125357211287616) (leaf 131954281152576))))) (.fork (.fork (.fork (leaf 136352327729216) (leaf 138551351017536)) (.fork (leaf 139650862661696) (.fork (leaf 15033172047) (leaf 123159530176596)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 136353669906516) (leaf 136354475212896))) (.fork (leaf 138553498501216) (.fork (leaf 138553766936676) (leaf 138555109113976)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),(m.upC 3 1 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.upC 3 1 [1, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 21] (by decide)),⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.upC 7 1 [6, 5, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩,⟨(m.upC 7 1 [6, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 25] (by decide)),⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 27] (by decide)),⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 3, 27] (by decide))⟩,⟨(m.upC 11 1 [15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 8, 44] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [8, 28, 44] (by decide)),⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 29] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),⟨(m.upC 13 1 [12, 5, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 14 1 [15, 10, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 6, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 16 (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 19, 25] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLR :=
  ⟨linkRootsLLRL m,linkRootsLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLL {f : Assignment} (m : Model f) : Replay.Claims f trieLL :=
  ⟨linkRootsLLL m,linkRootsLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 18 (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 3] (by decide)),⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 29] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩,⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 22 (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 1 [22, 21, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),(m.upC 26 1 [27, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),⟨(m.upC 27 1 [26, 25, 19] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [28, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 25, 13] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 13, 61] (by decide)),⟨(m.upC 30 0 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨(m.sepC 33 (by decide)),⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩,⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.sepC 39 (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 33, 57] (by decide)),(m.upC 41 1 [45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),⟨(m.upC 42 1 [43, 34, 58] (by decide)),(m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [41, 37, 13] (by decide)),(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [52, 56, 16] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 51, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [51, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 33] (by decide))⟩,⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.upC 49 1 [57, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 1 [50, 59, 19] (by decide)),⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),⟨(m.upC 51 1 [55, 35, 19] (by decide)),(m.upC 51 1 [59, 35, 19] (by decide))⟩⟩,⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 52 1 [53, 48, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [54, 48, 36] (by decide)),⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 49] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 1 [55, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)),(m.upC 55 1 [54, 53, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 51, 63] (by decide)),⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.upC 55 1 [63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLR :=
  ⟨linkRootsRLRL m,linkRootsRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRL {f : Assignment} (m : Model f) : Replay.Claims f trieRL :=
  ⟨linkRootsRLL m,linkRootsRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩,⟨(m.upC 57 0 [56, 59, 61] (by decide)),⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 62 1 [63, 54, 46] (by decide))⟩,⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),⟨(m.sepC 63 (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 1 [62, 61, 55] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨(m.conC 11 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 12 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨⟨⟨⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),⟨(m.bitC 20 5 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩,⟨(m.bitC 28 5 (by decide)),⟨(m.conC 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 34 2 (by decide)),(m.bitC 34 5 (by decide))⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩⟩,⟨⟨(m.bitC 45 0 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 53 4 (by decide))⟩,⟨(m.conC 9 (by decide)),⟨(m.conC 2 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨(m.bitC 59 5 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRR :=
  ⟨⟨⟨⟨⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 6 (by decide)),(m.unitC 32 0 (by decide))⟩,⟨(m.unitC 32 1 (by decide)),⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 31 0 (by decide)),⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 21 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩,⟨(m.pairC 31 0 47 0 (by decide)),⟨(m.pairC 31 0 49 0 (by decide)),(m.pairC 31 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 61 0 (by decide))⟩,⟨(m.pairC 31 0 62 0 (by decide)),⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,43759341570,39464439811,43759407108,43759800327,310099059052554,327691245096971,362875617185804,433244361363469,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,59379265671187,332092513292308,464033908625429,340889143185430,464034445496343,393666775060504,94567933251610,367281180872731,376077273894940,499222576205853,376077810765854,499223113076767,499224186818592,57720213538,62015180835,62015639588,195732667797543,230917039886376,459649822396458,477242008440875,512426380529708,442056560644141,477244156055598,459649820430383,512430675628080,477242006474801,512426378563634,58794086453,63089053750,63089512504,239718501879868,459650896138301,486040249208894,521223547293759,450852653797440,521227842523201,486039173369922,521223545458755,32174977212080062009412,477245766996037,490440443531334,543217001664583,477245765029960,490439906529353,472846644777034,490439904563275,543216462696524,204533591281741,490441517404238,486042933760079,490440980271184,490440978436177,481642737930322,34536448719079703908435,512434432610388,525628572143703,239722258862168,521231601340505,521231599505498,525629646016604,516831405510749,31947657310,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,22281818217,65774129260,65773604973,65772556398,67385397359,66310475888,67384217714,67383169139,60941766772,60940718197,56645750902,302267762492004626020765815,274910391472248,266113224183929,266113223659642,266113222611067,274909317206140,274909316681853,274909315633278,257312834621567,556418657325185,538822176313474,538822175264899,538817880297604,266113761120389,266113760596102,547623100190855,560817240772744,560817239724169,543220758712458,543216463745163,274910928015500,274910927491213,274910926442638,270504289996943,560818315169936,560818314645649,560818313597074,552017925607571,552013630640276,30507002302834934255472677865918615,3723878398533908715133967536281,295012731564574974149791899,36780085421,38390698159,40538181809,44833149107,7248122037,129756600832190,116561923903679,116561923379392,402469848453313,411265941475522,411266478346435,402469311058116,402469310533829,411265404080326,411265403556039,31289353326164871090376,33650536567599693697225,33650680682787769553098,472847183614157,481643276636366,468448598134991,472846644646097,481642737668306,508035851194579,516831944216788,503637265715413,516831405248726,2525699939344351588937154498775,110874169563,111947714780,111947911389,3733767402735228284338795843806,473913975381508598435877087,494455678061052546466844897,113021456610,228513546299462681098326246,2416750342639168027681126224110,102286266607,113023684848,2436495720376259463441191375090,297423793991242605182685427,308311653576219430940381429,28042366043830084112631,229723062631056051436032248,232141651959884456358908155,478750269027835068952154364,696981374102783342633197795423551758405888,232141651671581512439763202,308304126367774272855937283,470287788290532664729211142,67797605706495997883648211980384342283,27009186215327559356685,111948763409,3050424501049752422387882791189,111950074134,102284038423,3773381483992414502928971338008,5397352080218443683328783474561547331010957595,37634727005355653271836,4288292003014744089700254093598,284125610047548079492993312,295012731672674566863458593,302259054529800367040696614,2466237713242430244858865783081,2466273982050450724810612576555,308303240906033336071000364,114094805293,3763492480381408740881655828782,302266581756288516842918191,33650104160455031427377,308312391481982579375968563,70456386216624323759461067773664432439,372358007887384040822149433,2436495720376259463445487063354,59818018515166774244110451217749119294,297423793991242607867564354,24989077512599129068293976579412291,479958604479581744309408069,70457359891139638563532955323616923977,115168022858,116242682187,3773381483992360453135567294796,1938453072505124126963317885607733932200269,308312981777792938081489230,302259497341767518455140687,37635771961429442105681,3723878398533908723922275438938,3723878398533908688737902825820,116242878813,2436495720376259463445486866782,115169988959,3773381488715303467134850044257,85080734083956028483959120700346536295,2476177510334501825987165655401,295005647186089369313841514,241814238730091270764695915,2416716485041508486718147039596,1822468994867658184605565194605,372366714822651027402133871,163514598081719703039442622885966909810,34831632655246777520500,3050424501049698372594478256502,111949287799,680645824944624516937202231289189549871491,696981372074324490308988527741520248082825,3723878399124258614864468775309,9317956058027188911068416241286539404453251273538647953813,32470161148251430588823,454574999821002989960434073,3763492480381354750475570647450,114096771483,3733767409819642805337719968157,2436495720376259463439580762526,28337117550869238256032,302267467254038449236808098,20284846164662158320711406885867941,2476109802223759500190170059174,166172485690399667443894345174160052649,4540129834176254379,32321614270791040504237,34240472037204135481775,32026394321216353145265,459410703171527897864081843,680637185043761743939122031412482794525108,30506011840789780536690616122511797,2466254643221995685269370573238,2515783127635229254868411617720,278084522940520851268702649,2218658173032152683010557219258,2387030109256474025168583266747,2218641246004390540363750707644,2278072040624667082946726859197,2387030107042468368978693591488,3763492480381408751883483222466,34535655966782998516163,33945143970446965805508,34535439789602838221253,34535655962384952005062,31583672463447323906503,29517817253581004345800,30108185121534821667273,302259202175839138057458122,308303831273901293110202827,308303831273901288814711244,253902021276796855387787725,297422908529495076428681678,279289906697023172663087567,19554540751508868847492566442054107,1267801729533547841065361478108,3723878398533908715125376586205,30911660032861337989466484223644126,35049271596843900279592537636475359,696981374102595161235098419262847787504096,493256788495342665231176161,493257378863210619048628706,475112864947218479671546340,475123491568991181428036070,489630601404366731524510184,282920816586847326348251625,282920816586847324200767978,282920816586847320442671595,282920816586847328495735276,282920816586847322590155245,282920816586847323127026158,282920816586847330643218927,2317687329479453339226283119088,34536232493511633539569,30255578934535570723314,34682797512225863111155,28337333750042583896566,28337045488880106607097,28337333719256258318844,166173054073294370488600753118338093567]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 22152403416137816380608747421823090060916894303953599063211468776535560711198342389853157631463687185508977289258986814923594584202786639071291925532203829552042112365902503819924558867283220119691929091252468982749025978267589439916670359124652640800526656805950620749802776046187518616740883757522664598465752307431479891950703119121186483819485262263652358650105796133992349178650063350109131735937830878549479144849898086179330420379560799188384052178858245324323868402778326639885074187797812678001871563553131782999363157474359832461039074083778144519918352704811685661915664855162951148622828392956876892562782128204694741171528031914694374537773173022429215568319335020534506340913101877282106520937207286777207196994243319638912094532524125791069889761616022461979622721973000988935807111528033855722385460064606275231916132110686736947877195955353018462976037310566465243018946502204031436499659766378210683973909538024729016619945617690899362460451922885099326144031326499213968606569510637736079152782311200164710123918423054826990329386220263701264186922345591526051615825813425677868132256014581058141517532012469254969594549716591339392973544642077194740066472256222334560111170981817691193660147416115009134850717890295247758741553628697600008637526580642638869014135781042621121766305222484027293812235412188231405866068467961913499006523288035366490742859099669305803142476149046858351905989510809458500141744714194926133194282156404919522306270497426861520586752229699168777324560341318397428779160987149224119665848727745235278042326675083445109043868880504609886353684599189148443708961719508769805372852178369365669699489778495237705580893107946252060414103576675382092959886034878685787332148237556781917330739371606975115206616394716755005913438733136645878139985073075345407803185674791466900794884604274828070448078858721502129969271260548616729665567996340243131450886900908300440778313748072992830249651486417979838980422969283185584490829296354322417594995815547027190333752072683827486435020601996282082449027984199048825616085380425327001013217822301685399842963035318499796256128491202718605952119291342974920419810761887622045154772807162961731995756081543930935325758802713896170121401681601772135889744487663573180228205855916814735409590288805339432983526196214761512893293284806167517859689069460761297460386545615085053109270205766608249506464799173445637342772425809872614424300449167488832049472087529292373985732718063152222331948476333413327959406128112496790714828699147374618567025254934564844818708570546526590049946800124349332392024454741237210352106638149723262314260315333414663131442427100265853325974166136405935971309464787677785029079663680397505240790224068109882919018109182615040321210472533340846605214521453683108149061396550472871787836757164141053348917214494872617870004312001980524836060733601003235597405167228895763674988937094729465190307375787170152333329004935001984675613048700487400355603975553665714864522803075560289366593589393556817858392295435051606893291930361170159178606123015573817831689243127298775445416251399130898144790606070398696803973924649319141897711905901099179529419613497467599396925558331954430668623674312388906211139632622036728281265044993602849903390067491754277117709890977651863870435859400811298309749443480507573462461810218681998543263441283954720958155090927765246225381611381219881539383132258938433737731185317135136966216828749519621071035097959457005379455570441302877520021918993998595673456013926085265754890248850031101238810958403520185785767925629155880167012082511510562205920059563578060720153707121524613301322646733859983574426639280132143316403979521345363521047577363804148135120045199828005017463888814567216288986994992363072437476104093619501816286177475618766772770163888686277471084560187493715219674274034759868767899888679545563089268194290939095450185552386425232707134681982919744833858810131550469565592023741327591304866800350144226099826443692151958957558462551208971007762387363345166217454423177550076148795985475697736966489579634933069560640988969026785925440180866361226260091506192525487038055670165623732398771851904357211899009389664480454102986421709024240085030208511882159328553810781142657181877949884608283650)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [291385954105665107338072579,295012731618624756815860228,3819512132756705798,3773396000105323926129932505609,232141208373131048906035722,302267467019816075650634254,156867889997223168684656616128699699728,264782796933714012697235990,308303831273901288814613015,34978161647371867460120,2060145019929785945975989375513,2436488466673677744489534296602,166173297343346817027320409715485774364,10170294133399294109311005329425288599973433896,2218658173474874540779586458159,28337567983399742738993,34535493832798366831157,33649959783549092663864,2337514919485481402737951380029,9612937585880030404177053209725538007038655396531092525637,4107742508908417607,2218658173031756291474678878792,166172485690398457189837095243128574538,28337495925805704811084,5397357526731373475494443725714463767805497933,291386101481450518387626575,295012731672674566862410320,2337507670653596706381431476822,1350403942564537833399225782042702287704678,1361255759516408360197053730528824851632745,15578742729772703643040896451089005,1350403944430539332438731522341208832807536,696978714185903634628921937929201616294518,34831632655242214118010,35126023839124121129600,302259054529800367040795268,34978918342278345527955,2476109802076023400422259462804,295010370129103360006689436,308303683537808117436682910,308303683537812519241290419,4120019211105230403093096338102,1361289658887129440048280389664088835232446,31879811277092125315776,156865536980183764192241651472345666242,2218658172441460481117046969027,37192905966481298559685,2218641245414040686809516610246,264782796933714014039347915,259947093583189105867264724,3050424501049752422387882267349,297428516916237797708993238,301050571432054504695730908,36602375944750834127582,20852842772501821809555395412169440,4143813095423578849,2218658173032098639815028773602,3050424501049698372587767829221,18243686561005654557808087485114705637470835434,3423140386208715500,37193104124837518545647,3763488853161210035830299431665,27599482034482358162162,270827720638989863851168500,34241282748907394601718,34535439789602838319863,232136189759849295519191800,3050435381382074904257051628282,1901671769201714720458137408255,44214974365898902536844484252674918008472383722241,2387032521352242679496432882435,2476167837747515523384649159432,297423794045288006176936713,34979170576848733147914,166173459780896683008791194393155670795,2466258269556732706572237542157,302267762492004611255800590,35049241881443712377145271124759311,34535601934582855078673,2387036154918913922263687664405,257528356446190115056554774,33797732162838648165147,3723878398533872664338930373405,459410703171492704633393951,3723878398533602450560311923488,2476109802076023411421133738785,37634727000954654069552,20284826335851861729320266833138481,924931777783629687219590047155542843048823326352020293,308303831273912283930989382,3882326258719940343936451810120,2525680596383591735890014737241,11062509097488693951017125307846814380531061595,33945143977044304171868,34535439789602838385501,3060255481682175350000681489246,304685908918776304995668833,1901699577742697300632583803746,3549205980934083430,4594082886394811239,3927605124642083688,29518339688731844580203,37635645810052944597868,2525689065948707464516047213422,2218655753852095678862229246831,2387032527107716926675613651826,1901671767873459075158502282099,37634745028553745961844,19960278086147424687383575307228021,308303831273890294772241270,276876482798848542256010103,291385954105702490733384570,459410703171527889005482877,454574999820965605759783806,2387033729835088219379450680191,2169124850849731419436969726848,3050430545678850488933465330561,132938378350957311183242123299696677764,3050387024349236258299932611461,1312287004208619690571254432823024769504134,10385792185696870026159227760055175,33832327020622881016240913838642056,10385792185693475230774514389128073,10385831803403870788840456084296586,1263270388984785606976159265425265105310603,10385831800987052239343518724789132,10385792185695836269885367168308110,10142205168611741242949953351455631,19960169089388443691848181800866704,166172810535768285987940306368754324369,169496691514600756586147933799960253330,59819560017913150879960194246011720597,1248192555934793988723529972610682611881254232887858070,2268180609716298340578940162980,2476177510334213606610425713574,1350389322679107626046644106750268573062062,232136190786685404796588975,156867889997223168684656622728185385905,10884075942557275600637191778385415789967578036,307102431815925334666122167,1328615239042711351141929650579851876242362,308311653576219420471169981,1399410589795486789484453142734697555497920,1842265156787323341012868404161,232139142337794793436517314,85080409416844729344488270072202433477,142243623378374542994087395796564579272,631635859755516942799583328910709858898889,1901701993380420958878332621771,163512407106055497606972960848680129484,308312981777786339131888589,10526997206099347379422238043349551516364051408,1822452069906255648387078722514,3050424501049698372592063321044,299847992103141523242324949,169492148215240293500751020913695134682,85080734143383198392956350007671034843,2525699947904559663630645040092,11106816582590939504150934732870630285139514336,4278471909355921905637561996259,1339506268869355976484090651544859076203492,20690444828251811549352871388517349,2525699946428766116524559078375,2060155902623273661480957252585,3050406367162458202950262363116,3723878398533872686337485444078,1328619227943643260345179929275338797880305,89162127075855619837187561506078106772426585019380,3109815400085126236027799540725,285341177433676756256199670,11106816582590939504150934732942698874293720057,75530796289642182928853973964002519221832705611829576202327038,3723878398533530359980925162495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 30420555288585006988972514146777031458234148448331961859071265316900776907726041155014859786494604155119381902765524047525407441873756246656325516495939310776440184917796389012484422170504580647650423548539265375670679091276173309917264826700722336842333412708695650374769925735943519672791038652619064165918298251290538191335888714440308629933136206114472932292896173758047613189665893083856105187020067839505509260836624581005751040710600713309132460807704894321146530367077290081256530797738638257337470776382790948586012209564524310019790030437492835286912589120910385728084004812718717465807146788533139472303199430523076254798629912036216585894470077275674790015402329532021625349989691681276688035482730743287259870249779949636190941218399943183974416943180040294196869438426183732401643173437338261066663643280617509881035485725107186841256655223901261975537217600270957227227264336956687299276801201245239493611840249651382384453863026923423074198790850636723733200414511310993040916526574280368462786825697837250341877543504662061380990808091967793936292366564970182341012071608648879433263182668819683474324277725815233477359254571577550962440606559209504324007217821903209711456601225475671678558095207119947984781718679223313726987548874078906579054938767036913028250730388841225729512499101805585241956476176445908992851704889078694416649916324873937725608254844281891014667766848614442453941104951720331690515980730745125789296249792174123300367826188402432360854704653347484602386293192168530815231514908323198658944182039307897551641037149892394645158946084463332462026907547236845363719709185578084141410454407484435795552256493225353751564705124587758978745116806696663603081392572660454576295237462657377858787531465038617087361567591769781817879991324175205787476200331279215773047016071591102392824763570979452280658980118144620613542365109763279721924469131601571808953425866500435149242943545471406448233371334641593605319703925470764018592581611733925305423521335024328484990368110851824091289394030453635727928202558072673468910401739194583049375012005450030146027573756391497097558416818013336012172759631448762867148651355447816879602984256001297664247428947147599301059441957249286168393957677527408228935915428627926671887874139281523623842925815198760275918504203592411780190906005956537876920199881852188783430991954933039823613182542612619108909287793725072166448889517503044973721932918897642358706936399565144050387084274601308712515306156346817108028515864239233315279859426510191469355921599936848787941027928928282824311304946999048939369089003575076555453957609619882629339741333620936805623263022169809111386835760123627564898537835454819807377038687080096662523249849100673211443608940150695667325652455228077490558217248645778557795654938632150685552875119163446421615057832649707469244331871988269383855045517912081111885169123389718546070533317496979662768285646612706757098874889314796541807207912974219869617045744960584966887680296546194818655419490085882955624559402127265431132291878951896691805034017994298302640657614803404620919434578734996067416360014794836007498824855331451993078623545983406389046275585220042346514300930496695518419461546337515356270049883553639902934808903222102268536451928034846769477620886784674849203896694082888091250583015475149036409275614754487021021472108459862187992261654160252414252144870983126810221348447379005968289799619159510187865509785968831057176788706384857201570309295668958921722692125506347571748499171874190248472497968145300662695799525703480763284426293507873087887224225353123446055754479724635701693549590097875045492054621164248119387345461994456801021612810786400336152153021876508595209241496224360258109578534739280930477457632)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [257529536695491077269885953,310731275310006506849571843,1045415228786829455761797949068030960079879,4040868417629307667988055331849,4011157856686458541390476350475,18243686611517535748265115081422649414880793617,1045417888541014099398050326985730058032148,8564166793420803048093654938728425091928101913,295005647258153567938286619,3525799527258447132141183702044,308303093241988962637878301,2337514919485463383940321645598,19959772942531243344146863953220642,308312980876996044913447971,8564145010695967387958122796378375657061815334,156864482255269084122517870610877518890,3549170796561994801,20690444833085301362648715664299076,156867484299498984165461861715700356165,308310915688428876219192391,631603954388920033909855359428586725708872,37635645818847963878478,299841938616372116359255126,10973012111399755795027998877694579765382485083,31436548934595548845158,86239034538308701467591607020203508237276247233652,10884075942557275561019482563130647828408308861,31436548886215157978239,2337507670653596726175056696448,1248215940095051657335478030690127781386894068532057221,160191122354913103394714178018261079189,8564145012689565923378682229689880355033715865,11151418072988325348231544622017760805120906396,7552712756891713281311940932553330266192906948998160651423,1350403942564537838235371818403174439130275,5068785936013400014397254930122249689324684646052296622631186172417205,2436554964677522463775326409946,51628672045519331568547708128583010338561504435330040441640277,2387036154918914045417848608086,1045473723013787379295648540649696664753497,422945697301828875044042310281941846314418853656389641841004549573,51628672045519331836211099012727827653433945903817112128099825,1904761800178355458523268268750011705519327034823880064612917864868474097119827455]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 675891041135069307639468574730565879385844669099295823818525462061614559124713155098655435284528166289409122646272748936546973558503015278849375744231869562928180093624421873665591618846758642087873754600844671228763406726041871508830114138685045761894524516792747089972182846128416061221716260978143230329959290881874720225735754060680812247263376079765712957218560887547353721052607426968851333501042873699367748937587486867523288840724463837955230933081248801087372729345826292481894052302741046487933622054722181779547521208715931990267059703300260042625142764198207228205812548340652271835543232507497868319760087847863535476249961314520965381044154632461884028518679872456178572323000469707641504781945825441776284819581785302482223622702857699429001234927678300336230151377539618529656033689806385354451947983846327368721269086704651205898111846228614346245136770370217625578050049861872008816503798237397736172397165679915664672197954967962602938448347695130391334169686272985328577903512910211074069343973575428534232355409697010922730190691002154535339293726779465612985494822224979474594200744090810513096854647606524198000698703585425019087498755081566872504582359719456947303545855077772072437897023405452858473302184041944703480978126954702449910974134320217156014123733861395080526220005562131051419707760733673658713135686221939749680236875710137848781505758031028388960472494258092994419389101001510016638250884759815116244856295507453637178675357523553989191045929826720161796730941441056212645711116844115650622737591527910123968104855705733694419314061373937789612387134646439359790147062993451102108689354634744526865671210143174897034749305262455695149527399352698626628048756192250789398130061982815684892958018220965769850318723457363314294718681380807232813402638626056672589073359709499144352638389984389098057472103725531423169286415257960175768327021729888741364453519751120356799335112685431901116927944216380033383585765910537858970823005802048519207824677893739576501304735334994254609156486231746928097678884218215869774474761770590226906737178897522409336275757857530614887055665653922882642902315707548765337240480406977614694391157846542117004845104241654953135597870010017926691881860801375425526074642579020231398121680420010914514598195924037241581156293203981594637403191354814351100492464036292575166621735826331336023154864363142630244017407491399649721609020942896022150187127843018139509147923436785409990653620176536743139705001708195277410038610296832995926943297234890112126383737358834506498706456365634881251628805074135177157608204042060623283570564661190053386696647897248005662672931015323146983608991760447093449201832122447751950420890003787654638764039579449778934396536034086302648821919598994465713594565733173376775021267975653015499001580294909464039264184175333498380601535736249498203913259201442753593831807051360726624874924179059110943318706445198562072806166870605703383766990022899476627541991318120393216873923749090937504468099427297157066259339452106892143858103126839098115841091200838267592171686377387628654128346269525196776345483220633218)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [152370109874884235514584720543080860936445150565954,921962006456507968910149039603818748306626229120996931,264782354121709476276442692,20689959497721183594624232047253061,17363723556930486205332934054909510,19148862829528684590510480895776327,160191284693422927726531352298708735560,1267801733813949064304158611017,154207811155368126830118547035684607562,162184477422205975481192584299027633739,2227012525819863090485083991588901069461068,10385792165142178875053005404935757,140908553385004486398664453036908516943,85080409446521439331226377345578440272,37635591797640520963669,160190554318697226955851508165967353431,1125496570611628635657637923419512651812488133839361625,295005499630151183516178010,1372184677047283867656652486919145144260187,93911471977828523793493733342541775212889953834592,85080409486188720408187519901994620521,1285060426521840917223159052494453521684079,286547594045691218167338612,166173459780896683451999504693614679672,166168672528053819742415013560416147065,20852218700795442247100202308900475,1238062155109366094078000535164,2545513033014703918377827079805,2525627403647438611418224432771,308303683483742931675682438,10385831803403281015463050269529737,20690494353107233696700559842612874,88066090088961827920267897760843994341866429486732,252571494337917327025512152811161130640,10385831787681637027841510403774099,3723878398533872699523302987420,924955161809826997618558896934771811892736100497823394,11374741344233143026665970424520516869722543781,1350403942564537838235371818387785034733222,297423793991242609478178471,31583672463447324006056,1361292982525184873510027553890273642747562,169492148205331934383650076477307754159,304677644092602646525286064,1312287004127529645686165697612793291740849,19229834001948184766542715505776308,93180676682902568962084638587973632195514295391937,169492148205331934383848276646917314244,19554303001731214255016497054389957,2357267558304716979222925645511,574732601452948053571295941898314931421609896003704520,2387034944959824541289252132555,1350403942564537833399225782042698529314509,763344508180630834655385001966662034679285515376662242,51629137975060916522983240666920293275096653495077351340676992,51629137975063474374030269568283303149946085853933335220328346,11240925961405122494493962567966579992288171938,11463955215389638380991358274294269773209704360,6179764378841642654581004851449752304142247408101702768556,15603949485625096699753651686402187743528985429195575897936825210818570939251773708287]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 49851089167017975432515537084419033641528560195631378316392005175206750421914826513967473292262405364395719857713649270115474337926079810767948777967685137134385765790077119207512872385559767549121464774440428400652197550291913233683712971426908375009097658589130307979404662758421592564190871244604807887480922406250653258192409641337200993842728868484554735032820409743388691528302983042457196551733636655552621609172698890798733799119196689058115982677443839845336162641769109762863923454289410894425808277918956366267595426489443331797896831574762161165059912324435271759072788972587293697214592053926209466173920940447873324237178853988327271785468491230002962217733342416955425798715077681551687958857263100042059337711897798678471293878403868920923965205726442193785303358262699072686648770167929268029862985268577042381454504390727687583706231477220443054950821144264311997305634297470134006133537951835874615813234462325800479705695546150698663239829726677478434469192242554257412103132693982634471158001939452283110672421643081648783577824126259544203609958186506125635305422742064221108405801612402028013400227364831406702956625919072317795117815435148761814429526093941279755932712697814930259637593713945559166527932909875058782034774829067439508002304783587200226784167011780200628072245148603095853259020492093282609869975911588577001614665063252575882534149529192399410019900952809316186634411032704640668496234354449648385091109657088525493177737223882647213760081367857226606008819908309546738210614299332584748418837254395789223092339749837609894682478840932098847564679334042819107900765433719559411525561668279716875490590293866940558600024615544279150118803804716636425069286272762211337621012514422294960285010095401349350615335687179419698298790334375901376237855281556413696278115177746337830371568203582017270990593130484009355866793506553163572525727466934578552945430706743457320172689985649075149495139654960821681929507260933765989922305490097947531744119175004096981029438754253937598025398487077262755200478421577842514083013661186749574160953367594754489013562802945696058343473310410416979773863314669606480244698006898959797576065905236061962738849020484783798197438031135176320484877372459914274607691622736397218847734000388830845972843948318867150419898546930461058012340929393169549580623268582975532216246728655803892994739952906107170994194936629967915114933460659460413423702482733811607572002052741847403767399155499340708740890116680200694472315511022093804468030769123541603125098161646065937506578915511629957561949931794682603771766701712446216061614435777314038391082072102569560800810599160004526976631032490985172753106955102745549929392839688342851706705999919187473032033877155533408437007607010538520292500636114813027457334330465008030469368727472536554815141331220402587981914695767601359229368477252151304139949608050817223439386664409966022415672590022486559720424122136496505842556128866067283973949984232813038112465885621292469802844981050224480718186283693085228204574398404)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [33945342142024709740675,51629137975060916523108467901341944330086827129925829395781855,32026880723170248693984,163512407106055497607063043837954627811,10973240797101630572086985925557503430237100260,93912854950745110769308796068974814712028066748674,34535710009978527062330,51629137975060916522983240666920441827901367740710339235584388,1388497623081710134379239978071175636982149,92085665541178271826701136163141753884571637946761,422945898291699028156457140730249044342055051521281157148135692771,2476177509301538271429877996005,163514598081719703039046286329964927462,28383418776045395725839724756170197534216991795279804257955517370530568703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 300221083259145066782316814537151033172445578084279388786100918866451359473065642562091920327468917832744176371643137303104603885189408442396913726465665058276481082046483169986186741644470472469589138312835570147398159043491132600477046861807173232461533557457789470659870286471481379005314842850741848345242979471963692060921640896260536988737103367361552923371170409622789870304420214062989359523534812435334774240338156051247542484229747944353283651501621514636055532814548921783115190068314198842327314937751883163495689391267071349150736955787597962026194609993772408405371361567974585436031749716173208282837401411099704342289530127024688322865995369379600750787944714726764991711617333123665237071919296156429665260853881994266058510370217256248062102365576175776414703389944208138102944473222188413571223817961172485114775902575468766725019621212173717900499691749764485903571438398809053724343267993167970031711610010313126423052602878877619586240679563496540543468342078490014540518080372222856099151119369846655608093311047777646676051315869200941166802517154273120494893122116323831102710647391098287405910188262955693080543846652937819933456494796036888435992472252384042230081174653200982034732470270266410860172219572506426849836432589829849999473032185658062060310004021392974049833966104081934226633885577968703877801276663134222096331176586939434923386903110591643331696515288396003341940155575334563538069462658888692007331308855247632949663982665676688555434987042843467231354471649076702010537876295979870838534306697151608102942509497220642741162318370953450636526393615206687623120416786071320411411555117798930087763744480623952793186804289098916224415058326259579413221542051977613352956882091698740546927301566688465324775147451738285704608281827573804932439797575850256196101077396149412430453135348637796271584760026520835856304904107970737309767331629181000135808572356908650244208808996118692586814295710476132357939410665391630162659441994401420937346502119961087617577421647183347155804603263309787620631017376171526576926682412021241376203883637418427660308492877222734399933804005904061111789119920193989924491985882330701877543466051719004970479295980929165220082335378085241911090286155884761527193494417909121017164697330662624507038973123275697669886057049549347334303729551125125526429393105995878643014758908682495435707040380546065592665446752784795427114602932905326736947129977907419434205996335662132157818264696667102722942862009257503027352638493726173225497986810497331228929455525504226721200713717909354032032481784675576932517650852206373483596654643376525176536788729033276089423850214990072481266955865806296185972305919262778233260581187910394548671842041642272260989208190845212316432374343193124590294365028440924564936815947160015875394013049902490128139692810977560)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [6302385006721303286496977620473666190256012893174789085778,6302385006721080104817097056134513429202236766094139628506,1388500948666985793454237206055815517051870,10225384981258663383808508672981747436612320017241899998195,83314157510999076118361882613694354751051222785012,92085665562964318677417836913749490758582625803256,15603949495577525615922889763964587941540291494470174633019030547783703145353810582527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 20149230040348471709798094410132153809108855638640021980277219450790460034000478382828934212705057596684629036921247086839211791190025419072047810349341739481042029838043725531796675976848787225722786166690994393904046143532901483915865825791367432719142258844968502895935183990200169126509507235620729673521809708346831011006793963932477678584933880101892297654020225862136588799594427681834283327187632437560021248974914613267862243498099739468708112212555653791564597177396787299905796041922708448876456064822667833687804492757225115749368628098343616439905903187245305384234747911345620584038638527737989359325323042381613616837135773535861538754008536122754478818057965163013025832364440125935611413240550667083634909593321885741705037136417711519466476489567530497264786465126810711279211987350707963877697946957182231238041117616145771288416232167298793276219001165369011087720175949579375253241668185961093928869869785248992669319498630131613054470334417330168238236231463912346394452609580881590649518225037121166008963602606224918121719135297185237817204141786607253886908632185681351678251370512912251092583747898259554690811137764956013679976982250537886247514730369036596508875464378077999302730218982539890172840907005100898307215771649454010711436175161276006790655896598412710140467926495201136050313841799401421032185143748080254733035167093007735104326402055981162562687820829468794896419437031665142071140919284516164019380047482172896638335150563599009650522298089315530685976945541613481413226740648356099174858786064690892431823231254161137912700840866965651948965923990681373844571031813839134928249221781184409904232287403814813684754120303088257678769747362072534625891840808103340328063625400344505382558301094027929751813180176695363090843586723705085502383487665758163288147669679021569426467766408204458521140527315637866931570983681968012002706749683081390618705392660298415803456170966328964118018724812960848772449557418270691087283490873034984892955165054945087839429372046884334314343295895461367124311438313626310717165383590194101303980071964831241715455011162116412212724594600068367074082498181423205495287134434156991848141810623961329622071585724673218939691324422130203715425533605462315212177020635074197520421976797451806910880698366441011761805574674883855236322205028586640183237604227343963383830347944057555281841518115299436419281533277374036596792600273969576257414821395369259336328592137308072257711925485325959931879408348886442964817485676135143182894134680447915812013042049869841095032686747036899540773354992391829491221227064023353017580342299779202863547787005945233673558986338567349113879076158784653980441470234885935789324602757662702763937488537503196828988955092306291432108964944023948622198620710781975599251672)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302385006721080273600474443507235417659292690651437899006,37634745028553745440019,20689959497721183306338862059887892,93911471977828522657658951018652357282365483293973,232141652212086035491200278,232141652212138812049333528,33650104151658129169690,34535439787401395215643,232136929016888057851682080,232141356775963674126196001,166172485690399667443894345171471867172,2268138292737368874524654050599,2525681811507679491046239509802,19148862829528684230178511718325549,156867484368849016611632218903063960879,15577900838654786720336648629001521,2270491568369928514640777886967934911651124,15577940472081513693895267054525751,16771205821806619102621641527964596402951724345,1137536423954477793999473423364900642253970059176058175,34535439787402737392960,232141208373131048906300744,308303683645916501410684233,19960010633063415109118804873715019,1045430517748546137995944670989486627003726,1339506933239945138193621799231560516803919,3763492480380958365525487557969,70157788263299323919131843512538566310413762600276,169492148215240293500552862530090835288,33945864616762796940636,34536232493511633542498,3109815400085126236027799706985,276875449727126210991496558,3909590726132735349,304677641894839429151235447,270832296386564773354937720,32470161148235592408444,302259497341767511475592573,297423793991242603572075902,2297874244812247170029719920003,11151701220486367040981610134582468858364304775,28337495925805704813963,232137667174925385668238733,19797533475160510240076926719237536,8564096014688321233604334018980980594627157409,3763492480381408793662777597348,282921259470834682499702181,2109704938332592719011907378598,310731571484877536777739687,3050435390384896673355184512426,19797969284462789176591503024594347,153836785633552338595481368313203176173589721554349,162184396282660411125807307862310264244,2436545287220307378778097262005,310729210013405725803421110,310729209581060161575853495,310729210085463319841349048,286549217142820971910405561,286545675367958819676495290,308311358410205264472972731,308311358338147670435044796,310731571556935130815667646,310729209274782401565826496,156864482245358307891485306070427377089,1399410589633207689896656520353733568110018,310731571556935130815667651,769334106730538963967820837566547617996702251276869060,769334106507357284087256498413786564220575170627411397,769334107131952377541372054114190546904372758384516550,310731571484877536777739719,127620736111931769593753142673377598920,127620736062405704803730866324807622089,18824344281917986357102609252228554,281713514260855157166185932,1267796896192209237516976692694,93912854798261386892926418117817362506029961879008,132938378350958520847093678841813540325,1388518230497150404073249592267380055088614,11062421990519836482704572960341127273558056424,163511271310933197108482555917449043433,372367600248352166950608362,148890736912881505357664078534619733483,769334106819741944761943330132690491087295697300790764,575684125701249842745355059351057322986848003734535478120184675936545352929019742059357992333123897302527]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1773226600289809608629503637224731773063773418622798448020409603299523628459082907955761202738232536794237224870431781649520988522956146797660898943814334444552261379212081403627555905782812661607615438623332705800668487922408878013992870879155859495538447400370072300088954548020978537742597211173930244478186061819703549364979102039825235734500562478964332680256157690909758598717808089688549079727602335527366494974962998327380753387737060172936145707528977917486412247561940185971764545893470183835904713842764447128497711185756463746196474705284249052875456371726285829058279974972804757736646435971253497310503305124327243549508947475923217378643870214956705569310503631862123484203599874328072685145103561090651857828572390214558033309029986191396143716429304706629351442044066397935148308149850771628761299183773150643706759743226789898459003261644929476530999204685901998395157225178138602304652904299891225917807811055091764592713807175174414990396227030922433200872745971006733909699795209949085750984279603017289069128277793544175322776025465925437031551283384484283415535210026344205314090298137929926841292208900702248260539278174008069630829552027651685020538301569860915320364170361033038802568335521854790722877891374571055610916802412127156035380036800151806278341370710692530369821227468600626055469086922705817621675970100014105544870826348025782470629555633891558883868570423049308868293910183781693231259095865593251856034112808306073379294979815466807026707613526817980788378641895599164940042208746084182678564644666497217423745789179804815118899967573617552655076746180335097990491222295867461218818072059986702191448096472502994477177334966570699965783684707421027418506973482875014452302441714330897437790107670150023781540412342917173025262984010251431725949070093866976148696063312202377390559542191782944489435801843245169824727132192069598183846955662706854565782837764605660172559407681999804968806802384474708173939162425079730068694150808014937289343531172329125061469764836078238921241390056309468103841869377668209030386484543245854201860141236457895398529510437661376614844292288525626112416057236468656778404315007392984358433761815203548703955118339764881022546782720006750560077196758233930240768842548802632393619236715114368658898202216369733763767007818319202923228789453639567874234542706246371513580190561391246528314680622743237334468527818702270595407413122394681954733471351951703146668953063373589975625312287457308485896498950217471255515301436718436696211932128006273834626247085611796647023740494903103995587900052792697581096373844428264013877656133281978392158298260520073091021545173968727041062186914661302724224024883950136641193731021013185480377526957607429778889047894379635141152068970034366463464669577097985595844331847900704312299876147827586121594845421035886531600637910146578976209001698478916627238140895982960649551357368813145553980812143697830533915339872799534456096198218794380522102103587160475192566735597695467680932030056038839246343807021856336116666854494791800575063130346228769937166311778182960844128080383399168944158712807038304205398884312680048018580887851494508140385584372493474347611574556814806138435015971411951396699155164939306082262786470049095078943216180665944572589893008708596378332537455082173987490468718241487053154632)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [769334106507460733250195050950790053351872828429082391,769334106507466177768065785966205467345591736720465805,308303683627873512377196431,769334106507357284087256320144376278027742439279992771,6302385000508270871242804667098270631848179927257462382565,1361292982119477239760712461903320050343913,769334107399561319923739531812619166176153096456282103,408134549249832013665073406692229067273598132392157050256096239609,49218264967165898741027489993451208428829273277071857952366591]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23457612475020441161930230138353240498982546421531425499313313108719132621187368373919519788983168861641752602721255835782976776979325960069220471444900510022747154145606752772415134136988466539032231877873625373593040388002751623994863451521372873595638440701691972635151791156291872539704772967756283372846709037220687260775701427989842487610351677356199870774884057188309719004702348322914043546266185435108641654971633825573053610383532578978145670240424403461739788633048865427332648034143773234302849464368158302689103677380034083461336504253359940556375940340888195984967516113523631400045962410968054132721666381995498776716848541448838929346400376717331249042245079661560677408706859942174511112479183909317165126498606685700028033910812285055554340839973545104348677430452994141135884107498410575173299844648980053896757922139537504239571397459965746403871178932438392076099683086766362702685602890198659643995923993810045732622698735394760401130691004669385290440391097466368175487465252452924436274202975948807641378284363328848200225427337595502222090472988588095319398630583778001146632636228251513022958078334055726160742939185958470529461515457039566353391289159089324014486765494137755468414816453248683852652159488207187092181692093348516584921569788351821858669983239709574914084135965646097731019623922464607128529406418607371550669742992847085919351555825367141434155426282002111876441939532537528071235344314323290186406468047199914169241750229147706226680051741844924274372056326682349232877145926111375675039709591175136189358982194387645900692116422430167720972174368237002121016554158913614874683337929556710325781303460390029822836034933818044141525253137651377240500476732191346270601166443273613140435945912727550555525237531522193198428352428302934129406916649219452026740856221716313951806848819090538791587097031380478281900557006764300898440963131143160276900428377729411392158745072350881329387359972327542539733389558993445069300314360210824214089625760097490292193729694204302219230489118417830134914952794245224636875420457413310423849143096068201091902688362320148247974665155767237954437706038498079291059328718929429454569410704529918809294113825594837885024961411011758622981384898927953168652274114821292622875284999044997552990774858196611644038483364606764449002087538617863010996418620238338350683843355604051310353124115633517569684247552846390219452328303401219131063851599207907858066771977519004312287636270986579911835786777669531282414662988662155995782559545231741383245075167068597353206224148164383806987781015994942097976155116621371376644643241807045966764148057892237168431662063789005216472071143357485103385761801659471490486690993815030186433983559269061684631876499310326077319655140847953944236343675206063722640043218249595509926525095247595590678298)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [1399389981893129981981108309740588025291007]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 256 s8 8192 (Replay.Compact.unpack 256 8192 147371551410390434308788422678657441557311097644575560606019430044151967237092613024412777730967220986598691755936435246927403014524955994051287974350744379015926801233369757789908324969679036199498328578762669474948432487239193787608100910882618173718100066263697212026128353665250241379295640221985327810333266578998320444484571752646001976102822982842567518221514224016625638344421539269908757891506827781070835717146315584147285719844287104564171901098672942487727354341498032498588749396978720991901430990096576588696519710546632977636254352967300571853118830769455420931048138212257194431686583617504564688078818273544590184668631747986026093971256162202182397776800162048911646061446639859520688788862125065106012184037203912944127673207473603911014465617357601716220908078484220497532094228826233698518830485435860916172248463106779149237547527838947182974748821264366358009570166839669188266658474129400647125381717525532691114209821889564050449188299805502916675363094302286399082979257888665139008237379679435572625736818363910454508131802649338455502445998773943730599069539934854583072356618282824460859921291465550722389725601858779091192482708784079940307505954848430606177924161834879944078347359921823268899454789579570288827466856433053743423656716793059016594337464112912328702795350366544172545690468988479995276053329080426676631978498552853350308013702827298323934750699560701018846228302959332713756266201833196254601)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126373013694853145695145828509167654623248384 := by
  have h := step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))) 8447
  rw [show get s9 8447 = 231584178501592337520581971511939126373013694853145695145828509167654623248384 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have bit2 : assign z 112 = false := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 63 = false := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178501592337520581971511939126373013694853145695145828509167654623248384 : Nat).testBit i → i=41 ∨ i=53 ∨ i=64 ∨ i=112 ∨ i=126 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126373013694853145695145828509167654623248384 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126373013694853145695145828509167654623248384 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126373013694853145695145828509167654623248384 : Nat).testBit i.val → i.val=41 ∨ i.val=53 ∨ i.val=64 ∨ i.val=112 ∨ i.val=126 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
