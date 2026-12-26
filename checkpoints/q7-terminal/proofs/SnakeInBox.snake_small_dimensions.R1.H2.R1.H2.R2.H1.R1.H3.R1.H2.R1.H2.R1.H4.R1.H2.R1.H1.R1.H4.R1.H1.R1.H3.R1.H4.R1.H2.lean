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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 1275109379))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))) (.fork (.fork (leaf 10939883651) (leaf 10939949187)) (.fork (leaf 58638879653990817760051331) (leaf 1089541))))) (.fork (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 77524764762243)) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 90719172731011)) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (.fork (leaf 1122313) (leaf 22541666230281)) (.fork (leaf 40134926016521) (leaf 40134926082057))) (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 92919001325701) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 110511187435657) (leaf 110512261243017)) (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)))) (.fork (.fork (.fork (leaf 7379454317793297612932) (leaf 41232558546947)) (.fork (leaf 41232692764675) (leaf 41233498071043))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (leaf 111611906973827))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1155085) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 95118293082253)) (.fork (leaf 112711552868493) (leaf 95118293049477)))) (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318))) (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))))) (.fork (.fork (.fork (leaf 26940249612297) (.fork (leaf 44533509398537) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072136)) (.fork (leaf 114908697043081) (leaf 6493974569610265067656)))) (.fork (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (leaf 7674638256168252833928))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 46732801122323)))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 46732801122309) (leaf 86321931657363))) (.fork (.fork (leaf 117108257235091) (leaf 117108525670547)) (.fork (leaf 86321931657349) (leaf 117108525703317))))) (.fork (.fork (.fork (.fork (leaf 117108257235077) (leaf 117108525670533)) (.fork (leaf 1237015) (leaf 84023517546404981246148614))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)) (.fork (leaf 100615582834835) (leaf 100615985504407)))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 118209782161559)) (.fork (leaf 100615985488019) (leaf 118209782145171))) (.fork (.fork (leaf 118209782210711) (leaf 7895918115861830975622)) (.fork (leaf 1253401) (leaf 84626873552489231146975240))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 101715631349911) (leaf 119307817394327)) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 101715631349909)) (.fork (leaf 6789122479188201341064) (leaf 7969822190145161576596))) (.fork (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50029859659795) (leaf 50031738740763))) (.fork (.fork (leaf 85232590831888008332066826) (leaf 85232590957988797898440714)) (.fork (leaf 87421711769747) (leaf 102815008792731)))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 1286173) (leaf 88521223397517))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 103914654638235) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (.fork (leaf 88521223348365) (leaf 121506840682637)) (.fork (leaf 103914386137229) (leaf 6936696433977169445004))) (.fork (.fork (leaf 8117288054694580748428) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316))))) (.fork (.fork (.fork (leaf 8117414157133615890572) (.fork (leaf 1302559) (leaf 86441664369572614550798350))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326807)) (.fork (leaf 122608365609119) (leaf 122608365592719)))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)) (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910))) (.fork (.fork (leaf 8191210140627843072142) (leaf 1318945)) (.fork (leaf 53328528793625) (leaf 53328528793617))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53328528744465) (.fork (leaf 88521357631641) (leaf 88521357631633))) (.fork (.fork (leaf 88521357598865) (leaf 88521223381137)) (.fork (leaf 8265006124671624741008) (leaf 1335331)))) (.fork (.fork (.fork (leaf 23641983311875) (leaf 23642117529603)) (.fork (leaf 87650737709102135901454371) (leaf 91820295217283))) (.fork (.fork (leaf 94019318472835) (leaf 94019452690563)) (.fork (leaf 124806046703747) (leaf 8338730055520019054755))))) (.fork (.fork (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 55528894275619) (leaf 29140078370853)) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 95119098552483))) (.fork (.fork (leaf 125905424130211) (leaf 125905692565667)) (.fork (leaf 95119098552453) (leaf 125905692598437))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412526040113757855906) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113757855876) (leaf 1368103)))) (.fork (.fork (.fork (leaf 25841275035683) (leaf 56628003282983)) (.fork (leaf 100616656707747) (leaf 100617059377319))) (.fork (.fork (leaf 127005875314855) (leaf 100617059360931)) (.fork (leaf 127005875298467) (leaf 127005875364007))))) (.fork (.fork (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)))) (.fork (.fork (.fork (leaf 101716705222823) (leaf 101716168335497)) (.fork (leaf 128104447385737) (leaf 6789194545579406164104))) (.fork (.fork (leaf 8560118009301034123428) (leaf 8560081976655523119240)) (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1400875) (.fork (leaf 25841543503907) (leaf 32438747504683))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 58827831861283) (leaf 90068884478223274941366282)))) (.fork (.fork (.fork (leaf 96218878664867) (leaf 102816082665643)) (.fork (leaf 129204361732267) (leaf 102815948431523))) (.fork (.fork (leaf 129205167038635) (leaf 102816082649251)) (.fork (leaf 129205167055019) (leaf 129205167022243))))) (.fork (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 8633913991695749628042) (leaf 1417261))) (.fork (.fork (leaf 59926403964965) (leaf 59927477755949)) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444)))) (.fork (.fork (.fork (leaf 97318390292645) (leaf 97318390292621)) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (.fork (leaf 130304812884139) (leaf 8707709976289488486564)) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (.fork (leaf 8707709976289488437388) (leaf 1433647))) (.fork (.fork (leaf 61026184060971) (leaf 61026049810471)) (.fork (leaf 91276186993368266130636814) (leaf 97318524510375)))) (.fork (.fork (.fork (leaf 96218744414351) (leaf 131403384971431)) (.fork (leaf 105015105872015) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651750) (leaf 8781505959783715651726)) (.fork (leaf 8781505959783715618958) (leaf 1450033))))) (.fork (.fork (.fork (leaf 26941189365801) (.fork (leaf 26941189333009) (leaf 26941055115281))) (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 132503030849705)))) (.fork (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030833297))) (.fork (.fork (leaf 7084346957107568115856) (leaf 1466419)) (.fork (leaf 63225878454323) (leaf 63225475784739))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63225475784723) (.fork (leaf 133603213615283) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867)))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 33538930286613) (leaf 33538661720085))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (.fork (leaf 101717107859607) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)))) (.fork (.fork (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838)) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (.fork (leaf 31339638497305) (leaf 66524279119913)) (.fork (leaf 66524279119897) (leaf 101717107875993))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 136901614182553))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (.fork (leaf 94905178115550791936065562) (leaf 94905178124557991190806554)) (.fork (leaf 103916399583387) (leaf 138001528610971))) (.fork (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098)) (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546))))) (.fork (.fork (.fork (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)) (.fork (leaf 1548349) (leaf 33539064504365))) (.fork (.fork (leaf 68723570860085) (leaf 68723570860077)) (.fork (leaf 68723570810925) (leaf 103916399665309)))) (.fork (.fork (.fork (leaf 139100906021045) (leaf 103916399599773)) (.fork (leaf 139100906021037) (leaf 139100906021021))) (.fork (.fork (leaf 139100905906333) (leaf 9298023808194401697964)) (.fork (leaf 1564735) (leaf 69823216705583))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69823216705567) (.fork (leaf 69823216607263) (leaf 105015911309487))) (.fork (.fork (leaf 105015911309471) (leaf 140200551866551)) (.fork (leaf 105015911243935) (leaf 140200551866543)))) (.fork (.fork (.fork (leaf 140200551866527) (leaf 105015642808479)) (.fork (leaf 140200551833775) (leaf 140200551833759))) (.fork (.fork (leaf 9371810785588751483038) (leaf 1613893)) (.fork (leaf 55531042054213) (leaf 55531042086981))))) (.fork (.fork (.fork (leaf 55531042021381) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125907840344261) (leaf 125908377215173)) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412670170696942895236)) (.fork (leaf 8412670172895966150788) (leaf 70))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 198) (.fork (leaf 807167736395659413314345648134) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 15503909063) (leaf 14430036103)))) (.fork (.fork (.fork (leaf 15503777927) (leaf 69521130762156212991049862)) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 48933703852103) (leaf 57730333745223))))) (.fork (.fork (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (.fork (leaf 8560262142083443753096) (leaf 74)) (.fork (leaf 202) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 121509793849541) (leaf 112713566560397)) (.fork (leaf 121509793849485) (leaf 130305886871693))))) (.fork (.fork (.fork (leaf 8707854109071898083468) (.fork (leaf 44535523139655) (leaf 52232104534087))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 1712209) (leaf 53331750395921)))) (.fork (.fork (.fork (leaf 101553901283135817486237712) (leaf 132505178579145)) (.fork (leaf 132505178579089) (leaf 132505178546321))) (.fork (.fork (leaf 8265082710607389065360) (leaf 63227757764691)) (.fork (leaf 63228026200147) (leaf 63227623530515))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (.fork (leaf 133605361377491) (leaf 133605361344659)) (.fork (leaf 8043744303020015894674) (leaf 1744981)))) (.fork (.fork (.fork (leaf 51133264076883) (leaf 48933972369429)) (.fork (leaf 51132995624981) (leaf 46734814781461))) (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)) (.fork (leaf 102762974726248130400518164) (leaf 121510599237843))) (.fork (.fork (leaf 119311307530437) (leaf 121510330785989)) (.fork (leaf 121510599237829) (leaf 134704738771141)))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))) (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 119311441748167) (leaf 122610110881991))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 122609976533143)) (.fork (leaf 135804116066455) (leaf 9076798002144061571222)))) (.fork (.fork (.fork (leaf 1777753) (leaf 53332287348821)) (.fork (leaf 66526426882133) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))))) (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 66526426865737) (leaf 66526426865689))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (leaf 136903762043093)))) (.fork (.fork (.fork (leaf 119311441764505) (leaf 136903762043033)) (.fork (leaf 136903762026697) (leaf 119311307448473))) (.fork (.fork (leaf 136903762026649) (leaf 136903761928345)) (.fork (leaf 9150593986187843240136) (leaf 8265118743802991411352))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150593986187843240088) (.fork (leaf 9150593986187843141784) (leaf 9150593986187708924056))) (.fork (.fork (leaf 1794139) (leaf 52233044189259)) (.fork (leaf 51133398212635) (leaf 52232909840411)))) (.fork (.fork (.fork (leaf 104576584825608357357961242) (leaf 122610379350219)) (.fork (leaf 121510733439179) (leaf 138003542139083))) (.fork (.fork (leaf 122610245066955) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 53332555817045) (leaf 68725987057755))) (.fork (.fork (leaf 68725718605909) (leaf 68725987057749)) (.fork (leaf 68725987057741) (leaf 68725718556749)))) (.fork (.fork (.fork (leaf 105180088500219139439820828) (leaf 139103053766869)) (.fork (leaf 121510733455517) (leaf 139103053766813))) (.fork (.fork (leaf 139103053717709) (leaf 121510330736797)) (.fork (leaf 139103053717661) (leaf 139103053652125))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298167940976811344076) (.fork (leaf 1826911) (leaf 69825498701915))) (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)) (.fork (leaf 140202699612375) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 140202699579551)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371954918371161129118) (.fork (leaf 9371954918370892693662) (leaf 53332690051161))) (.fork (.fork (leaf 53332690051105) (leaf 53332555800657)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184)))) (.fork (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 63228831637603) (leaf 63229100073059))) (.fork (.fork (leaf 63228697403427) (leaf 133606166798563)) (.fork (leaf 133606435234019) (leaf 133606032564387))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606435250403) (.fork (leaf 133606166782115) (leaf 133606435217571))) (.fork (.fork (leaf 1876069) (leaf 59930162520133)) (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)))) (.fork (.fork (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705812644037))))) (.fork (.fork (.fork (.fork (leaf 134706081079493) (leaf 134706081079461)) (.fork (leaf 130307497435301) (leaf 134705543946405))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 1892455) (leaf 57731273482311))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 65428391780423) (leaf 61029808136231))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108203214782563847118798886) (.fork (leaf 128108608413863) (leaf 127008828350631))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 66527500755045)))) (.fork (.fork (.fork (leaf 57731273498665) (leaf 66527500754985)) (.fork (leaf 66527500738633) (leaf 66527500738601))) (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (leaf 132506789404901))))) (.fork (.fork (.fork (leaf 136904835916005) (.fork (leaf 136905372803303) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457)))) (.fork (.fork (.fork (leaf 136904835899593) (leaf 136905372803273)) (.fork (leaf 136905372803241) (leaf 132506789159081))) (.fork (.fork (leaf 136904835670185) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930565173323))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 59930564976683) (.fork (leaf 61030076604459) (leaf 130307900137643))) (.fork (.fork (leaf 131407411765419) (leaf 129207851638955)) (.fork (leaf 138004481532075) (leaf 9224444023324234498218)))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005))))) (.fork (.fork (.fork (.fork (leaf 110016382146554406048989228) (leaf 132507057873125)) (.fork (leaf 139104396091627) (leaf 132507057873069))) (.fork (.fork (leaf 139104127639781) (leaf 139104127639725)) (.fork (leaf 139104396091621) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (leaf 1957999))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69826438324327) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 132507192090855)) (.fork (leaf 140203907735787) (leaf 132507192090799)))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 9372022478413690945710))) (.fork (.fork (leaf 141303419363565) (leaf 141303419363561)) (.fork (leaf 141303419363537) (leaf 141303419363505))))) (.fork (.fork (.fork (leaf 141303419347177) (.fork (leaf 141303419347153) (leaf 141303419314385))) (.fork (.fork (leaf 141303419314353) (leaf 141303419117745)) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (.fork (leaf 8255332435) (leaf 8255332403)) (.fork (leaf 7718330451) (leaf 7718330419)))) (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (leaf 16846332147))) (.fork (.fork (leaf 16443662563) (leaf 16443662547)) (.fork (leaf 16443662515) (leaf 16846348531))))) (.fork (.fork (.fork (.fork (leaf 16577880291) (leaf 16577880275)) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (.fork (leaf 16846315731) (leaf 16846315699)) (.fork (leaf 16309313747) (leaf 16309313715)))) (.fork (.fork (.fork (leaf 16309182643) (leaf 75566940623010503428030642)) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415253) (.fork (leaf 68727329415221) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (.fork (leaf 136905641320661) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 69827109511283) (leaf 66528440377447))))) (.fork (.fork (.fork (leaf 66528440377431) (.fork (leaf 69826975260775) (leaf 69826975260759))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (.fork (leaf 135805995376823) (leaf 135805995245751)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303956283625) (.fork (leaf 141303956283609) (leaf 141303956185305))) (.fork (.fork (leaf 141303956054201) (leaf 136904835801273)) (.fork (leaf 9187586568371679461560) (leaf 69827377979507)))) (.fork (.fork (.fork (leaf 68727732068459) (leaf 68727732068443)) (.fork (leaf 68727732068411) (leaf 69827243696235))) (.fork (.fork (leaf 69827243696219) (leaf 69827243696187)) (.fork (leaf 67627683373115) (leaf 139105067229419))))) (.fork (.fork (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075)))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889492573)) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772))) (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9335178535360133824700) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)))) (.fork (.fork (.fork (leaf 141304358887647) (leaf 9408965512754617893054)) (.fork (leaf 2105473) (leaf 70927023841401))) (.fork (.fork (leaf 70927023841377) (leaf 70927023808609)) (.fork (leaf 70926889590881) (leaf 141304359002353))))) (.fork (.fork (.fork (leaf 141304358969585) (.fork (leaf 141304224751857) (leaf 9482770506747171700960))) (.fork (.fork (leaf 9482770506747171569856) (leaf 9482770506746634698944)) (.fork (leaf 9482761497348356702400) (leaf 3187075)))) (.fork (.fork (.fork (leaf 3195139) (leaf 3219847)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3416479) (.fork (leaf 3449251) (leaf 3482023))) (.fork (.fork (leaf 3514795) (leaf 3547567)) (.fork (leaf 3227913) (leaf 3178765)))) (.fork (.fork (.fork (leaf 3326221) (leaf 3326223)) (.fork (leaf 3457297) (leaf 3211543))) (.fork (.fork (leaf 3277079) (leaf 3408153)) (.fork (leaf 3490073) (leaf 3522841))))) (.fork (.fork (.fork (.fork (leaf 3277083) (leaf 3326235)) (.fork (leaf 3359007) (leaf 3408159))) (.fork (.fork (leaf 3440927) (leaf 3473695)) (.fork (leaf 3490079) (leaf 3522847)))) (.fork (.fork (.fork (leaf 3391779) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3326251) (leaf 3375405))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3457325) (.fork (leaf 3457327) (leaf 3375413))) (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485)))) (.fork (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3391803) (leaf 3440955))) (.fork (.fork (leaf 3522875) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821))))) (.fork (.fork (.fork (leaf 3195205) (.fork (leaf 3227973) (leaf 3342661))) (.fork (.fork (leaf 3162439) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3260743)))) (.fork (.fork (.fork (leaf 3342663) (leaf 3162443)) (.fork (leaf 3195211) (leaf 3244363))) (.fork (.fork (leaf 3260747) (leaf 3293515)) (.fork (leaf 3342667) (leaf 3178833))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3473749))) (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359067) (leaf 3539291)))) (.fork (.fork (.fork (leaf 3178845) (leaf 3277151)) (.fork (leaf 3318163) (leaf 3375457))) (.fork (.fork (leaf 3408225) (leaf 3440993)) (.fork (leaf 3490145) (leaf 3514795))))) (.fork (.fork (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3457383))) (.fork (.fork (leaf 3178857) (leaf 3195245)) (.fork (leaf 3309933) (leaf 3211631)))) (.fork (.fork (.fork (leaf 3244399) (leaf 3285391)) (.fork (leaf 3482023) (leaf 3359091))) (.fork (.fork (leaf 3391859) (leaf 3252619)) (.fork (leaf 3375481) (leaf 3408249))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))) (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847)))) (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103))))) (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3408255) (leaf 3441023))) (.fork (.fork (leaf 3473791) (leaf 3506559)) (.fork (leaf 3539327) (leaf 67)))) (.fork (.fork (.fork (leaf 195) (leaf 11678048302)) (.fork (leaf 12483354682) (leaf 12885426183))) (.fork (.fork (leaf 12886007872) (leaf 14228185172)) (.fork (leaf 15033171975) (leaf 15033491552))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 12483387450) (.fork (leaf 12885426187) (leaf 12886040640))) (.fork (.fork (leaf 105562780467216) (leaf 105563317338136)) (.fork (leaf 116558433779736) (leaf 123155503644696)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 105563719991326)) (.fork (leaf 105564659515436) (leaf 123156845821996))) (.fork (.fork (leaf 125355869110316) (leaf 105564793733166)) (.fork (leaf 105565599039546) (leaf 131953878499386))))) (.fork (.fork (.fork (.fork (leaf 138550948364346) (leaf 12885549120)) (.fork (leaf 13893107776) (leaf 116561118134336))) (.fork (.fork (leaf 123158187999296) (leaf 125357211287616)) (.fork (leaf 131954281152576) (leaf 136352327729216)))) (.fork (.fork (.fork (leaf 138551351017536) (leaf 15033172047)) (.fork (leaf 123159530176596) (leaf 136353669906516))) (.fork (.fork (leaf 138552693194836) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 138555109113976))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 8] (by decide))⟩⟩,⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩,⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩,⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 3, 33] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 19, 35] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.upC 4 0 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 0 [0, 12, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 13, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 7 0 [3, 15, 23] (by decide)),⟨(m.upC 7 0 [3, 23, 39] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 3, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 26] (by decide)),(m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩,⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 15, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 8, 44] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩⟩,⟨⟨(m.lowC 12 0 [13, 14, 8, 4, 44] (by decide)),(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.sepC 13 (by decide)),(m.upC 13 1 [12, 15, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 13 1 [12, 15, 29] (by decide)),⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 5, 29] (by decide))⟩,⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [15, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [6, 30, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),(m.upC 15 0 [14, 7, 47] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 15 0 [11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.lowC 15 1 [14, 11, 7, 31, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 0 [18, 20, 0] (by decide))⟩,⟨(m.lowC 16 0 [17, 18, 20, 24, 48] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [19, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 18 0 [19, 16, 22] (by decide)),(m.upC 18 0 [19, 22, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩,⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.upC 19 0 [27, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [17, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.sepC 20 (by decide)),⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 0 [16, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 52] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 28, 52] (by decide)),(m.upC 20 1 [22, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.upC 21 0 [23, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [20, 23, 17] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 17, 5] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 19] (by decide)),⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [21, 7, 55] (by decide))⟩⟩,⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.sepC 24 (by decide))⟩,⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),(m.upC 25 0 [24, 29, 9] (by decide))⟩,⟨(m.upC 25 0 [27, 29, 9] (by decide)),(m.upC 25 0 [29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 11] (by decide)),(m.upC 27 0 [25, 19, 59] (by decide))⟩,⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.upC 28 1 [30, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩,⟨(m.sepC 29 (by decide)),(m.upC 29 0 [28, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 25, 61] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 13] (by decide))⟩,⟨(m.upC 29 1 [28, 21, 61] (by decide)),(m.upC 29 1 [28, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [21, 13, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 14] (by decide)),(m.upC 30 1 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.sepC 33 (by decide))⟩,⟨(m.upC 33 0 [35, 41, 49] (by decide)),(m.upC 33 0 [37, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 0 [41, 49, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩,⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.pinC 34 1 (by decide)),⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [42, 50] (by decide)),(m.upC 34 1 [42, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 39] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩,⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),⟨(m.upC 38 0 [39, 36, 34] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 55, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩⟩,⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩,⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 41 0 [40, 43, 45] (by decide)),(m.upC 41 0 [40, 43, 9] (by decide))⟩,⟨(m.upC 41 0 [40, 45, 9] (by decide)),(m.upC 41 0 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [40, 43, 33] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩,⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [43, 33, 57] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 42 1 [43, 40, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)),⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.sepC 44 (by decide)),(m.upC 44 0 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 47, 41] (by decide)),(m.upC 45 0 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))⟩,⟨(m.upC 46 1 [44, 42, 62] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.upC 46 1 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),(m.upC 47 0 [46, 45, 43] (by decide))⟩⟩,⟨⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [45, 43, 39] (by decide))⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.upC 48 1 [50, 56, 16] (by decide)),(m.upC 48 1 [52, 56, 16] (by decide))⟩⟩,⟨⟨(m.sepC 49 (by decide)),(m.upC 49 0 [48, 53, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 17] (by decide)),(m.upC 49 1 [51, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 49 1 [53, 57, 33] (by decide)),(m.upC 49 1 [53, 57, 17] (by decide))⟩,⟨(m.upC 49 1 [53, 33, 17] (by decide)),(m.upC 49 1 [57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 48, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 58, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 59, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩,⟨(m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 55, 59] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 48, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [60, 36, 20] (by decide)),(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 54 0 [52, 50, 62] (by decide)),⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 50] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩,⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 1 [53, 51, 63] (by decide)),⟨(m.upC 55 1 [53, 63, 39] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [51, 63, 23] (by decide)),(m.upC 55 1 [63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩,⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩,⟨(m.upC 56 1 [57, 24] (by decide)),(m.upC 56 1 [58, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩,⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩,⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),⟨(m.upC 57 0 [56, 61, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩,⟨(m.sepC 59 (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 59 1 [57, 63, 51] (by decide)),⟨(m.upC 59 1 [57, 63, 43] (by decide)),(m.upC 59 1 [63, 51, 43] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [63, 43, 27] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [56, 44, 28] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),(m.upC 61 0 [63, 53, 45] (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 62 1 [63, 54, 46] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩,⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 59] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 1 [62, 61, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),⟨(m.upC 63 1 [61, 59, 55] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))⟩⟩,⟨⟨(m.lowC 63 1 [62, 61, 59, 47, 31] (by decide)),(m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))⟩,⟨(m.lowC 63 1 [61, 59, 55, 47, 31] (by decide)),(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 0 1 (by decide)),(m.conC 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 7 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 9 (by decide))⟩⟩,⟨⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 3 2 (by decide)),(m.bitC 5 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 5 5 (by decide)),(m.bitC 6 5 (by decide))⟩,⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 1 (by decide))⟩,⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩⟩,⟨⟨(m.bitC 14 2 (by decide)),(m.bitC 14 3 (by decide))⟩,⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 16 1 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 5 (by decide)),(m.bitC 21 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 21 3 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩,⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 28 1 (by decide)),(m.bitC 28 2 (by decide))⟩⟩,⟨⟨(m.bitC 28 5 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 33 1 (by decide)),⟨(m.bitC 33 2 (by decide)),(m.bitC 33 5 (by decide))⟩⟩,⟨⟨(m.bitC 34 0 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩,⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨⟨(m.bitC 36 3 (by decide)),(m.bitC 36 4 (by decide))⟩,⟨(m.bitC 36 5 (by decide)),(m.bitC 39 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 3 (by decide))⟩⟩,⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),(m.bitC 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 45 0 (by decide)),(m.bitC 46 3 (by decide))⟩,⟨(m.conC 4 (by decide)),(m.bitC 47 0 (by decide))⟩⟩,⟨⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩,⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩⟩,⟨⟨(m.bitC 51 0 (by decide)),(m.bitC 53 1 (by decide))⟩,⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.bitC 56 0 (by decide))⟩⟩,⟨⟨(m.bitC 56 1 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩,⟨⟨(m.bitC 62 3 (by decide)),(m.bitC 62 4 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩,⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 0 47 0 (by decide)),(m.pairC 2 1 47 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 4 1 28 0 (by decide)),⟨(m.pairC 4 0 31 0 (by decide)),(m.pairC 4 1 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 14 0 31 0 (by decide))⟩,⟨(m.pairC 21 0 31 0 (by decide)),(m.pairC 21 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 49 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 28 0 31 0 (by decide)),(m.pairC 28 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 28 0 61 0 (by decide)),(m.pairC 31 0 38 0 (by decide))⟩,⟨(m.pairC 31 0 38 1 (by decide)),(m.pairC 31 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [5100441600,36243148801,37316890626,39464374275,43759341572,39464439813,43759407110,39464570887,43759538184,43759800329,151735020720139,46182978195468,81369497767949,151738241945614,310099059052559,327691245096976,362875617185809,433244361363474,362876690927635,433245435105300,362878838411285,433247582588950,433251877556247,59379265671194,59379802542107,332092513292316,340888606314525,340889143185438,393666775060511,464035519238176,94567933251617,94568470122530,367281180872739,376077273894948,376077810765861,499224186818598,57720213544,62015180841,53959954474,62015639595,57718050860,62013018157,178140481753135,230917039886384,160547220000817,195734815412274,230921334984755,459649822396468,477242008440885,512426380529718,442056560644151,477244156055608,459649820430393,512430675628090,477242006474811,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,178141555494981,204530908565574,178141553659975,204529834561608,239718501879881,459650896138314,486040249208907,486039175204940,450852653797453,486039173369934,521223545458767,21745864785,25503961171,29798928469,21206896727,32174977212080062009432,477245766996057,490440443531354,543217001664603,477245765029980,490439906529373,472846644777054,490439904563295,543216462696544,208932176760929,204533591281762,208931637792867,490441517404260,486042933760101,552014168559718,490440980271207,490440978436200,481642737930345,230925093933162,230925091967083,244119233466476,261713567125613,244119231500398,512434432610415,508035312357488,525628572143729,244120844341362,239722260697203,239722258862196,244120305373301,521231599505526,525629646016631,516831405510776,552017925083257,31947657338,33021399163,31410196604,31409672317,31408623742,33021464703,31947067520,31946543233,31945494658,33020809347,33020285060,33019236485,26577834118,26576785543,22281818248,3664450022650534889795930886281,66311590026,67385331851,65774129292,65773605005,65772556430,67385397391,66311000208,66310475921,66309427346,67384742035,67384217748,67383169173,60941766806,60940718231,56645750936,302267762492004626020765849,274910391472282,266113224183963,266113223659676,266113222611101,274909317206174,274909316681887,274909315633312,257312835670177,257312834621602,257308539654307,556419732115620,547622564827301,547622564303014,556418657849511,556418657325224,556418656276649,538822176313514,538822175264939,279308438048940,266113761120429,266113760596142,279307900653743,279307900129456,547623101239473,547623100190898,560817240772787,560817239724212,543220758712501,543216463745206,279309511921847,274910928015544,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,270504289996990,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,552013630640326,3723878398533908715133967536328,295012731564574974149791946,2476109802223759500195002749131,2525699939344351588941450088652,2476109802223759511185823535311,3367337155829698736959615799504,33588581533914097254983533853282516,30506011840789485172599468301488341,311907879299243541086212311,23909610725211147210968,2416152794,4026765532,6174249181,10469216478,36780085472,38390698210,40538181860,44833149158,3490025704,4026896618,7248122092,37853958382,38390829296,41612054770,45907022068,129756600832245,116561923903734,116561923379447,411265941475576,411266478346489,402469311058170,402469310533883,411265404080380,411265403556093,391704363136410020340699390,391706724319651455163306239,31289353326164871090432,33650680682787769553153,33650680691583862575362,394124871286943072905269507,33945864629959086248196,191337842970885,200133935993094,186939257491719,472847183614216,481643276636425,468448598135050,481643813507339,481642737668364,226526510551309,235322603573518,222127925072143,508035851194640,516831944216849,503637265715474,516832481087763,508035312226580,516831405248789,2525699939344351588937154597143,2337514919485463383937099796762,110874169629,305892768649057683332469023,2079965361398734984301899256097,111947714850,110337102115,102820909348,111947911461,110876397862,3733767402735228284338795843879,114094936360,4209126706414113260082641113385,461828554846755158853521707,473913975381508598435877164,494455678061052546466844974,2060145022143449308805405741359,113021456688,301056917940763964056211762,291385511383846930658562356,228513546299462681098326326,295010370147117758516138296,278084965896596592349352250,3268312835528038054057002471740,291386101679666085457367358,102823137600,232141651959884472465232193,102286266691,113023684932,102284235077,2436495720376259463441191375174,297423793991242605182685511,308311653576219430940381513,28042366043830084112715,229723062631056051436032332,232141651959884456358908239,478750269027835068952154448,484784271504135513069195602,102285480276,696981374102783342633197795423551758405974,232141651671581512439763288,101211738458,308304126367774272855937372,162185370026511246986551563982979010909,113022505310,3783299521305122794240196153695,8600633083084024076584563507335524,470287788290532664729211240,1938474340153056681989179226570437772317035,67797605706495997883648211980384342383,236611995317859348408950594707403739504,301055294375075096216506739,3119739471842978618173023195510,664302963572076130396118206641637491347831,83086648552810605844948581005076337024,27009186215327559356801,302266581756288517379789186,105505788291,3723877189608053071708579172741,70456386216624327301416111297609929094,461828407236833154376339849,3535697001172510454354219766158,3763492480381354750471275680143,10304702164991478401066422056653202,111948763539,301056475002715806500065686,10304702166201142054406405964435866,3050424501049752422387882791323,111950074268,4129922732009881355041239863709,102284038558,3773381483992414502928971338143,2416724951802412891149093212577,5397352080218443683328783474561547331010957733,37634727005355653271974,114095002023,4288292003014744089700254093737,284125610047548079492993451,295012731672674566863458732,3723878399419406515654096589229,10385831768338971542009828030419375,1881880445346907620353327534512,2079960525695456527984223687089,302259054529800367040696756,297430878405763610013012405,3050428136091370625695795515830,2466237713242430244858865783223,3773381483992360453135567819192,24339961177118580650671964993720761,2436495720376259463441191571898,2466273982050450724810612576699,36749283289814641971646,308303240906033336071000511,114094805440,3763492480381408740881655828930,302266581756288516842918339,3050406367162458202950262493637,3733781915305984538622387294662,691534197451538212190534726467527252087241,33650104160455031427531,4549901973968891968004872857263091306262041037,308312391481982579375968718,301058836456188620449812944,70456386216624323759461067773664432596,372358007887384040822149590,2198811232685478125122112393687,115170382296,2436495720376259463445487063513,461828554846790351815905755,30992789678531565930422283925426652,3783298311641415349487571767773,30506011840789780536677421177147871,479948568225676996370371041,24989077512599129068293976579412450,479958604479581744309408228,400169500385016218778800613,70457359891139638563532955323616924136,115168023017,30830520495764186410572067213316587,116242682348,3773381483992360453135567294957,23204007592447390939370031166296558,2832560357779561272978568679921,25475914766627096899847914417197554,25475964356764217491943257934303731,1938453072505124126963317885607733932200436,3733752895034952956850417570293,308312981777792938081489398,302259497341767518455140855,3733780710070000138491606798840,37635771961429442105850,2292417848774359043211937336688724541575679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 315032897055269146470942035407454517847892208728764401277218749383615781687452926857572235463296686950336525040241045956565793196489079809075919758066012676347536623135845790534956755731660989152800381472680566123333661943479887455318077591963008285125097960784819285542395660742682582616714283344629273617182665684120486990042392690497238408347287633859891665701341920030139477482388473972541747816773818578107561003329581977844398473155762723693173870336762813974252147189875050600977976989700667307521800172272323464336044270491792780807518104512696702459547109956909547619943479324153364368915905701110480352157947159976031944638912935262266952294756358612012969712360752848974418400917425625288512590044158806443525942042051946329815943413403442786184570605961973795211829490922095745811073709666341216212270424708039206594326037183869544057621459344696150468796016525660685289779218138042000591580013128846267522044986494747694169101708966103904705500203804588892934423502117608491123684629134272046622437102380777341620988895858225808698896522061054737255212156552703286988296450163583153893606298237054951458395190005129843663242490480583616707512343101691008947575639286075887410984006827202710384551690438390210337177970990875472716993869627835364336417702119249372797353286488745269572504919083430446385003078179391928389589483548895069387452161916296412743104687061653656945413112761705825165252570040088878108759244066917579640621158232531065894705328337684797356492779512605074537351757608029724676799925097421932453564371660081553088302770369105224004125061150952842714662357408382115035069471499200982000499452872523101159754834749176475836063533552444835699465612398398741671285071832980858405674831521869452158951537810238601332538685841127932700813442313742664019840842727872238850216485872070936542057242659815723529926151001417289606913766757790905724127248796367612539129399703894226347974609840551933565335925237406115114484667631433971592256781550308477930106165789097957969461677327862126284258599948726364260735663650435549694040370695028027673984574642644314589196555122943130518136926169369538905230092611936068834396837213695858245633178366002339190876708526833429440974520466266414986268725853151587380992653622509399609643528804556612734704874475283898672587593744823518312429122829708719633327715295833348893705460992223713843468143058293444984442940260833442436825383260412684349186151282758072700442538383842391200136699837497899862173390692232321444100071460345038228756597963899810820886858964511717940883149648200246889414039949785015650280851896073527598166411265442354690786089702171127573413730402498878742841231395869816433055345390508440185318943033190257075850694455085333324003603799248208164402274154950956446141480372265730116332716585429439036216606118440758023842329786166291383164193068437280344073250397546636135899100991152461238107422580242418459163817177944602009433801951213118272782056905642953653827357522773701279285904314182061399156243139601318538689664796972036527927154448937796329556231217406400205722758073009196518530699529867776274557370551520220588928025495227422843432295667051793237234830734563507662932791199338870256601754774518765264311854406310247611156192506137070033587280255733249834116084214909451412185325087562771090469560220545201613159319225242158932620531348195198043769644981629034232132923813558736413464777594844390974959772939995814870367158127369499903265189782145811644537110090123518490536766638142337258414565039294172694598262824687307943589703511441603252609148330385794539839157510796354071113283380971355281269169157686645328498561302500226665647073694953044626585694300797639989575689937044050812317249895393779542532545080142647447031768279237337117350401090696156650870121180395480765157614568107950420065395479633599925964793812368107749754954339197942481246526549507908997637258010323015016925354994204790660835316356870694671972133602130598091332063526119829469085337165800279253145151035210109791393720745933080135072168416194107437373935198756714037104222098925125172909395556329722172805330239928762019576834251175523057583465024021018436416518006810086277981715367092555820738943213909579361478184901076714890598694321052701689859916169440301112641166130657558021588975815580802112825917016699230680412039889292616852856102536668901764537253890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2436488466673677722497690833410,1257898213499594034883698889221,3723877189608053071699988222471,3723878398533908723922275439114,3723878398533908688737902825996,116242878989,3763492480676610742045980365328,2436495720376259463445486866961,115169989138,3773381488715303467134850044436,84567298582,85080734083956028483959120700346536476,3783299521305122734857977958941,113021063710,33650104151658132509217,2476177510334501825987165655586,114094019107,110873252388,2476107384224474260752938897957,305885979634683029876970023,241814238730091270764696104,1822468994867658184605565194793,24015571418791378817272311907095083,3723878399419406482655862362669,372366714822651027402134063,116241764912,30506011840787714231125196656087601,305895129976429694563029555,163514598081719703039442622885966910006,34831632655246777520696,3050424501049698372594478256699,111949287996,3624823851101936661010415194692,696981372074324490308988527741520248083021,23204334447303388507430738125689423,3733733552221550857218802979408,3723878399124258614864468775508,32470161148251430589022,454574999821002989960434272,3783299521304906568672933286497,3793203040733890019316626395746,116241961571,114096771685,2436495720376259463439580762726,28337117550869238256232,3773371812585659403318149386859,23909772878986988360300,32321614270791040504430,34240472037204135481968,3793203037191682791817545257587,3773395996563116707419159270004,3763492480676610709047746138741,32026394321216353145463,470287197922664710911758969,459410703171527897864082043,680637185043761743939122031412482794525308,30506011840789780536690616122511997,232141208409159846461411968,2466254643221995685269370573441,2515764992124333326563903804035,2515764992124405384157941731972,2515783127635229254868411617925,278084522940520851268702854,2218658173032152683010557219463,2387030109256474025168583266952,2466258271770738362762127217289,2515764992124405432545580159626,2218641246004390540363750707851,2278072040624667082946726859404,2387030107042468368978693591695,2466254643222374073399976661649,3763492480381408751883483222675,34535655966782998516372,33945143970446965805717,34535439789602838221462,29517817271173190390423,31583672463447323906712,29517529023204852634265,29517817253581004346010,232141651671449569433359003,2505894111331043939924721013404,302259202175839138057458333,406215605132538870822867614,340930363327552033328272031,442483380261475680100225696,336094070185633119124132514,319167042135229309839872675,324003336069812544786797220,423138205676134613663027877,253902021312832249476518568,379621450313938522672108202,253902021276796855387787947,297422908529495076428681900,279289906697023172663087789,19554540751508868847492566442054329,1257898213499540007081870234298,1267801729533547841065361478331,3763491271455336935668464652988,3723878398533908715125376586429,8600633083084024328786146398638784,35049271596843900279592537636475586,236630168396478300677392952305434890947,84415795567524424396280674722102874820,696981374102595161235098419262847787504325,454574852247050402700890823,493256788495342665231176392,493257378863210619048628937,4278468278593876283036271448778,4090301392622498481251604566732,4090301396164705704361229619918,4209138803052015969734732485328,115168219857,4129886453165805148516367045331,4129915477421837873158001595093,113023029974,105507099351,475112864947218479671546585,475123491568991181428036315,106577564380,106579530461,484794307758040261008233183,489630601404366731524510433,109799379682,109798920931,109798986468,282920816586847326348251877,282920816586847324200768230,282920816586847320442671847,282920816586847328495735528,282920816586847322590155497,282920816586847323127026410,282920816586847330643219179,2317687329479453365614562579180,34536232493511633539821,30255578934535570723566,34682797512225863111407,4863988760683451122,28337333750042583896821,28337045488880106607352,28337333719256258319099,37339633152164432024317,20284796639806441709977091107197697,2505892906980683546669371757314,276876482852898319552910083,295012731564541987458781956,291385954105665107338072838,295012731618624756815860487,147559886146107252658628867528794837768,3819512132756706060,2416735833167861145145346495245,2416739461273719756116578145038,162184964378319168934655794120283394834,2317670402747001198388252250899,3773392364619938926575146668821,308312981777792936201655062,276877515438073544204882711,3773396000105323926129932505880,249913038346299138246847887147439756059,232141208373131048906035996,302267467019816075650634528,2416735833167915194939288752929,27156778182317086839587,1881891329073773311748234580773,156867889997223168684656616128699700007,2476164203885642158507327034152,2179039251643550627919248626473,2476177510334501916162689405739,264782796933714012697236269,34978161647371867460398,2060145019929785945975989375791,2436488466673677744489534296880,2179001772729533281170834887473,411048357058066173695497012,504135645168392620147872565,166173297343346817027320409715485774646,308312391481967185406956343,46054019055549272021687671228885910572017546581351264513882357943123514191,277153449070441320806481346283101098834,85080409565402373451361176314947867486,696978715322273223973710376501422668944224,443691420259010822885675873,102285611874,24015403004543045831202720606360419,84416120135610192093977317069605344102,85080896402689043596913945956034843502,3525891407391679324835229602671,24989077562165678022353925388538739,10385831797359241744817104956593013,2436545287220307378776486646646,680636517184281176642360187802761217315704,2218658173474874540779586458489,163513705180270131314024230653755331450,17769470778161000238398614088029052,3921925832277013384419533460350,34535493832798366831487,36306615475246240863105,82955768706,33649959783549092664196,10304672454428764718536550725424005,10304672454427731070294098092790662,3060328028448395935792596390792,2337458098201018016701543388041,3109858921414632362678089487242,2337514919485481402737951380363,2292346735076584550212145894468149568476045,317309547632615659758158690172641915485339541842367378,483583020178604684298752915,9612937585880030404177053209725538007038655396531092525978,155537525928988365603506984596575097755,658856453806637001160085835856969646347164,17363723556929452935472018985325469,696982703249649489134464017534816590238622,37045314008291889779616,28337495925805704811426,5397357526731373475494443725714463767805498275,696981373615817330747753549064081286960036,295012731672674566862410661,2337443590648406740186888836006,2337507670653596706381431477161,295010370201160965587342250,1328615238961551985241418645183443440243627,85080409585200949090504828480282989492,3109912123743038355689201800117,297428516934256610371113910,2297893588806168727225953850295,1388516896887678726222996641882120607732667,1350403942564537833399225782042702287705020,302259054529806964110562237,144902403888464179111295630985744356287,15578742729772703643040896451089346,36455018197933184127940,298634195694498312483771334,34831632655242214118344,2436495720228595419067758449610,277154422952952319775224271699652514764,35126023839124121129935,5709671415985387253905879618565596069355459540,24989077512599129068293971209982933,302259054529800367040795606,286547741313379242513241048,85080409585228759254296400410623382493,295010370201167567220511710,295010370129103360006689766,276876482834883922386097127,3109856503562993133419739550696,308303683537808117436683241,10225193418219527299371861103900852836386578946086748230653,308303683537812519241290750,303468423161382144140186623]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 57278526802929305986494063473727408631009162011862484834609367432448196316082590149526882631145058544855748536457214543323339993650293901228274989273864104614770597753292059214195810508778747836505830082402714080351696108653363319519102326315302771655144392373658463900185277710708716238421963835949646570654804500923597801495844679005519829947123377114651653460049410247518876463603384117530067914358451199556835532701730421126995264953413239845228945397077570843847510887540883058994805384899715823296161896122293436134363240474814584282787271354454677026173558633468493890339450418929774421431029012028402813282682890417206422768773214116471173656733974552245897497260460266364119245141103417595750012003996498912410631961428539998746717426683547938728220778183269536713186944740877234516879230477819582204556721752502764395278158112859282057277119645293710734337400821734633198239993252680917464699369062540148821268698226630502191777513970951611312807010781399646153570078614957021915272870110276524385042350877553848934079332174543976894341798467531537382508572142475956545109849367804916076402973554058558719387557073207970675307897183466197946609938792133866255325958248056127275349699669460445511102050246712178892245895447083110961221577366934794081501288631784766996582720759903862217141233056724075802574914777123515507097144668010102887736561911923530434644313015502266950672793933714329233696193809729386981093102160196658223809420713296263196765012786883642029247530991238655118007399977734772478724215707888513069053055468505157943153766582725102012704804112895449364640680352500612048992616682323430632523408568400058063265253860100627557506895517762161619392641487974288170435616445536369079254898916984429004282206590733555723879309220276192292096121591313886697048603861948506690831998318435440865730194117859081106202858110239451641878635427244251957203413386855887928759026220232236643282159538049687398422005797422014759820705597225965934749623339698142436975426193437056872491550079393510742927485099625908453627157537285556922744603579249459070741132722424643020893627596272734399401347643722864700118291020422580495977690370067479550159489732928555692699997826671623141915509492856836260389996216216057811916891062750446285522246510263695013400275661692399466986360493804253589771655645099403357644455830483038957067393402267696714525056314371729511566252829038464312049156232231614026575575128132336403603347100553003202297070215075595354476862882470317116118003913539576460544782549747035743465990996010419333987462326010058723039427168529882178823695364908814891665679914876037139486657868311187105825936407999475427867436528645300735885013349421769567191751607603282606645022620529112873979528021605773992034384024799563684504060301494234618553198499097397063247303350522236298615840878058877179871997642915099671454918220887536766615959265558847867726175315382241794997530283707372366702159773666918503932516055199779242580945901599782746377918847323823496203085933615607470583684150678909911532559705386680732144610202876828102320553405347574027200320293858987940786768104072585148596868597211114442548250972371100528120009833564791025683801156684160675826390714756822056094753464901944433688703910821644504099515769229043293294445426494917503186949514606824842403085584901194161626218423490058884384253032174018440112506566670522948164519157636240511252516673175299952051460803424782185456465041047029359273940798470717951985888728047700306535068280938130705721548723997379452766117211432252547040547364304239684625036729818496587390049894773898718155373095987954544865234126718589110157748015410897894088373270360105864958020699843042790302362647429865666333174531035818208537986341937036086406137018744937534531551229772811758460756414188652527667568073248672748303686501333400097841872035126919793168349260516774176735006294633867968368456187253596632776017095493966384484906661608687589264701)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [28042438110221288936448,1862070986719092325309359887364,156865536980183764192241651472345666566,2218641245414040686809516610569,264782796933714014039348238,736385646435851453441022134830014390995975022057886743,259947093583189105867265055,2436561009897618968197820126241,77049926690,3836152894397205858900489783390719197829010467,297428516916237797708993581,301058541308287839143498802,301050571432054504695731252,2515764992124459475741108606005,36602375944750834127927,20852842772501821809555395412169787,2436487257009826217531498337341,3050424501049698372593137062975,31289353326164872172608,3050424501049698372587767829569,1065681701128784267321395332142932783121537472054203468,24989077562165678022353925388407885,3423140386208715855,305892768649011490688341074,3763488853161210035830299432020,2466267943767591090154230518870,261155133526676654541411416,222466703393909317098968154,493260478438632557954405469,27599482034482358162526,270827720638989863851168864,4129890079943263992403891164257,34241282748907394602083,696982703330798934589699265315005591983204,67798741600669224645452894423341995111,303470489268775985860318313,1045472393785732161168188804388404248712299,2227012519653604516969650643044061765899372,34535439789602838320237,85080409446566169586263853060223276144,232136189759849295519192177,2386991415807583766335438623859,295010812923025336249750645,85080896432393560500852723380489983094,3050435381382074904257051628663,36749337333015270102136,2515764992124333326563098498169,2505892906980809517703680070779,305895129976429699126924412,1901671769201714720458137408641,44214974365898902536844484252674918008472383722627,2387032521352044518912463148164,2416735833167915194939288622214,3050406367162404153156858975367,1355848464654430051048671358871071753245833,411063852395152285389952138,36306507388855183971472,297428369414349415783273618,2436557382677474330519436203155,479958309151519384916858004,165508440085283669840027175273118045333,297423794045288006176937110,2466271568626570575564973413529,302264220284781517201020058,2476164203737996141722784830619,166173459780896683008791194393155671196,2466258269556732706572237542559,2079966017986579111548333069612506427528357,302267762492004611255800998,35049241881443712377145271124759719,4413800345921787054,269618795414092307576657071,2337443590648406740186889229488,74445774203715786664649797383481398452,284125314881608709078586549,24014927624686742370886763183379639,33797732162838648165564,357850307612056555664676030,3723878398533872664338930373824,67797524626382444011397843746247808194,127621060600771240447890036323971503300,459410703171492704633394374,264782501767774641478079688,2268154009510857614275298366666,2505882025615091126907235734732,24015373314535170207209913720804558,745385576194940383406040508245691264496581225601832144,140914395432104807003874669159294047444,3723878398533602450560311923925,4090301392622498481252409873625,475123491568997776618755291,24339961177119318538453712347698396,37634727000954654069987,20284826335851861729320266833138916,924931777783629687219590047155542843048823326352020728,2386996253282290156061313078524,3882326258719940343936451810558,1862054061462415769924861596928,3464769507796361100818083231523464105145198648794627961620124906165527,5709682301696517132684382637595283649372755229,2525680596383591735890014737703,232141061844209301687637288,11062509097488693951017125307846814380531062058,19959772942531243344140265809810731,33945143977044304172332,34535439789602838385965,3060255481682175350000681489710,304685908918776304995669297,1901699577742697300632583804210,304677643065920486056662325,304685908342177013690275126,4594082886394811704,29518339688731844580667,37635645810052944598332,2525689065948707464516047213886,37340443892473248224575,37340461887071689807168,2387032527107716926675613652291,1901671767873459075158502282564,37634745028553745962309,19960278086147424687383575307228486,442483380261466868974720327,276876482798848542256010568,459410703171527889005483339,259946208121428378947196238,279289021235282238562309455,264782796915679820830971216,243019918301084286475343190,454574999820965605759784279,1267801730861713414372449490264,2169124850849731419436969727321,3050430545678850488933465331034,1109328479248702872074074789211,3050387024349236258299932611933,10304702164989264179202262459258206,33831970449157917228006705197618528,10385792185696870026159227760055649,33832327020622881016240913838642530,10385792185693475230774514389128547,10385831803403870788840456084297060,1263270388984785606976159265425265105311077,10385831800987052239343518724789606,9087618921352024811390322480584039,10385792185695836269885367168308585,19960169089388443691848181800867178,169496691514600756586147933799960253803,277154422972770233947747054236986676588,83085512351595613066579389929799947629,1248192555934793988723529972610682611881254232887858542,5621828497991854494834920804307362130373235666668855531446791720605039,37045548195469024040305,2476109802076023411418449384818,696981374102595161235098419262841076454776,696982703573979861394791368157268372231545,9317956058758073430759218042018397655946250032988809205120,2169128477774349893546155840897,10884048715314325628384766451984207245547148677,305886274782577213576648071,92815345918631005173034147193842331874929313584521,2337514925536680037839022495116,2416735833167915199338140571021,276876482852902735050085774,1743228743095197694121862141330,3109858921414614328486222697875,696982703574088819461061451322750323266965,2268180609716298340578940163478,29517817299764519409047,305895277099960736231200153,2505874764828293120124231488923,430393531643407235837728157,2476177510334213606610425714081,1154365406816391455905611411100814678300067,274453169950472785764128165,1350389322679107626046644106750268573062573,137752239000742619627779823237392694635347325785536,2505892903733876423708277282241,232136190786685404796589506,156867889997223168684656622728185386436,296213834703536110908839366,155537363669712743397447774189347935688,10884075942557275600637191778385415789967578571,307102431815925334666122702,1328615239042711351141929650579851876242897,281711742977052348728219090,308311653576219420471170516,1399410589795486789484453142734697555498455,2505855422014891020492617422296,1842265156787323341012868404697,2505873560772702162530139641307,232139142337794793436517852,305892916078840100493891038,165508034357877941549763662685065450975,85080409416844729344488270072202434018,142243623378374542994087395796564579813,17201464286141474253042658635290086,37272306354354142867972021413906551431710042625512,631635859755516942799583328910709858899433,2386996251363792715008245798378,155536227854774942888634960038787552748,232137667138887787992847853,232137667138881190923081198,696978715322273227605948756215245447370223,213516845121850907601273220905402208674297661529450173176763169993771260548607]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 405817220791320894479841078364097118484310800481367107543913420896380852873778117938593408815011735388908312731501187244719017076897890437284416424670048078414006855280347999710723958083986286319021907824313042221382189519728139477470550926105842189587895703246681671871054149725019927773277262737866883715449506271609111932377826094864428019221975976530709578388467479514454035337080670077160225886832717512698293314104621827104180070187370686257199002574880139096516206838586144039272784586972157455178322897459400414485138054345956836993550367901678299493027014161745298854339563845496703239313135920561291070471513387080490911902827173136545288829129758570577866008708884678114218565420107573183449003557162059764529599565563302258327240920664789532949066414894937753299837708763066063712643236679692202010811236933191763015299112669785469712405014506557903946199766077445672813220494318888345487989652840438100023269136012533049478028963343994908444285241771210660769500939639440015125204637811717042083562560759016604611281934676299339894306156158496643550172393063922503190795692577538879340044666860371274870793725153094308115233737084848149232836803029320967012500922429264869454583322983822011743717203980935707537804970422448642410808237450395382356570858738149057422484947926473247864371331592974905655268852190447744972326209831789642643137801618784525578225380793995945073771824289596250834639768771453216077863270699042209795111375102911423271911707688601736825871206615061818190388008861639259164101446471533736976347310299479578564198258562903790868332725950533928784187104600664699076945748519011714183986527229184357565504535149808797848089189130447491183147260791350302260812030993198410529920985801382027735509264344754381945600156669453723988238439324563671598572160640568860526239002324859193269045438451562675795670461143633684623471058059400517109966278462736364659455074978486737685797685840979312354008077710107071787739858852470710319034188031185034996864624778388410594386805720880379459595009912207057058900156620882190213136213916998470782457652075097354148115620075452913690862781849785306510069820974899991575920465580531775744179692529720325779824297952963940880540357733229243845002157313315455678712698337582587040320705726287844983038285536126775006961178893786351462915958271931812904623803093777476920774615345804078142402700263971624729503862430375189492127903995131597496763876115257209096479655532272335249338199387424555660872222869980575720304318244326114276796467504348251004369147034441924728987851046068585275259686325525847537312249054262616226412992033900557375747315135033797305647819741215573410068783800240243113815885971193428241695578204917141092520488360424909213339129838080618572534206341936113868521746551780232877098199148632343836649957660285160938066718420835343032290549662867363679859822418702768794387981978066449016402591579385363506141779098074015131283367857764025064269890825929806042149425850207308241880515178245826808334153096788410509780539697525009940770217170914127475234421826350015850632755573942320517773241303516034652935646843480222060659459756722243331052277254368928217023318082088183058009036961655081606744299978168317131641957363031292612408669511618951315135851693543039428354141463891130775256043614977784383681523478031531615103454746771427721513463026518451515086144759133748028429209550356513667195862452232844875731033447124901972377403272459064472394272270038504023021137177792863515685840029335829926486570265656008411799100453278445947685248414401225414490005695170089925286607515179891300767477635999786352211795218873620618046476223060047468361670416918349680385252325285320578314721014513688121193)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2387033729982662174168150742768,232139437827973541247882999,28558900518836120726630953609336616,769333375756538618635797376764329725086933533951563643,2169066817982630898791155373948,1901701993380420958878332622717,5709682301696517132684382194459074923416295295,1355837826611247120556491958693208275294080,232139438080313662872983426,163512407106055497606972960848680130435,696978713942881184696612296037158119315332,308312981777786339131889541,291385954105731089848113032,10526997206099347379422238043349551516364052363,165507790582669788243555286333932967820,297422760703314519340652430,1822452069906255648387078723472,165508845664166816709109368794273290130,279289021235262444668557204,3050424501049698372592063322006,85080734143383198392956350007671035799,296214573077765996479420314,92815345749835000119780699085401423287716140816286,2525699947904559663630645041055,11106816582590939504150934732870630285139515299,3723878398533368230394339825572,3763492480380958365525756188581,305895130102515090966091687,4278471909355921905637561997225,302264220266753909519620010,279812878904908069673603906664735578027,1339506268869355976484090651544859076204460,1862070986719092325310701672365,1377623208848203631473545008152266949007284,20690444828251811549352871388518325,3050406366572054293003138373559,91354602577429544268510369184872008674293646890936,8563954436618376301135137823358614712854124474,469075615591746287521896379,461828554846766162560096189,164844150140446770134434710692234762175,130087384310101247648974839492996190328034858145735,170826163384637491978709303207789991881,85080896392761338715544414417597962188,15165835354228767508129492564037137063589615567,302259202175839142352951250,2693850619857224027070871640020,769322778442371256279880222000405409026464694825949141,3486193907448908450652113344471,4209138803052015969735537792984,3050406367162404153156858845145,2505894108231648681763192969179,301050571432061099081242588,1355812570549071329741503637531088050460637,301049538324314381729175518,3050406367162458202950262364128,3723878398533872686337485445090,1328619227943643260345179929275338797881317,89162127075855619837187561506078106772426585020392,3109815400085126236027799541737,285341177433676756256200682,1812555803146926324958976579563,3783299521305122741461758973933,1901697157677070433971502847982,13738456961186595902223666496351076026942330864,2466271568626570575566047320049,2842457833022835164153287350258,757360023414413585053361130730090726242374123203336181,19148912316906225125729595191334904,1197921552703225793265181708919627336816636,1339494970269310793653317756845070382798847]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3351019838147820117942382024722534107985015901115845137473302881781053344771266198059589960769599982934397857807965668993656537623992951951510244495498103777605589906612921974973361373577869029212032159075050535090410801508824422184900679059139250346151945429514769621436641822643179925589378221629390887545300449635726422062728310344740638991750780664268364928962213567280493131064555222212527102226732181710822809295012377731457903498911882785472442523340001924197106125905473138177133885461394944706812821937902358998148186119254444976757665094036595853609528163227320157472615151119311593468851834373026594763185594864463914877937676211990735292235251767470315225970573203780858629761657346905576127655969474694902427934638083909585646395509630928448332742834538059175258800643535298285310575966863779806125503249314532289742896865746335180265881880392731497589263601332030830626156516827869168634339230481451109328597067315178352985555663787847355478963196506035579270868931498186760166029767585767311933165588149652229665377861587218868034807774060390379085149125271980799954624791730693897371863770601182910635377734684564659069048899056135745630891134790308850792565028926237488879206595197376379093253314293563933355067763307899707885955208507437778861797275180285471830821126234258060736632921881338820457238030385168907381165416429757689327892094474532987796260390470261646644345543833368086116308850742914816317062873227297985663384435183045277852299633506517331880475547590218813295106271868802213263320093536655331801207422137009298337363566130506935353330993125114621455516311477280208570843098502119471469700270415845733494320467776296690384834349233870773727025637662938705507588138529191564705135680440236236054452181509255661803395481445300064313870201617190244796458040983334121829718373311543387072588637027611751860449534233596354870974785768413395054722019029396062822238457827843833094796423373319728465859430347720246320601271787205816083907746486429367235004647799862277841978360578289840031614974067415220619564942784576660761487324120171725098742962698418196233373415003060181684614247934517728236595579639906178214074658354822674073200006645043147369294238706611599571567807747694557371840310072953714896258946794028716059802523351980815219073256507856906997197342223856162752866510516402645633276116775713246666770729252759364099685272751452850999947824540694979061011269776441383042662698640629370296361117704118545636964166271839664261436018340379622063901955161016894378093749106256464672937699187878714472783998624098218677865039605826464930213520099479614278398120138844133676400333222017880253956514448465378613636733709884234180674554561720487984629734016683328128042334878453904304962661799733358794192887520058634887352042145423613110494310921525555568890299323805243408733388709541342943479234033516580212030520209094544908224659989784476269216127491922671852608314909238770212423048882899568482981301065298801887708909334190601332487865282988559514474077028101396913795265854527352831834004581087446040)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11106816582590939504150934732942698874293721090,75530796289642182928853973964002519221832705611829576202328088,3723878398533530359980925163545,257529536695491077269887003,3783299521305104727055732283814,500954137036009880974044662539743251405224,4103816290598992944945419095045572007941413289,20365847024664745532887587247626668,1045415228786829455761797949068030960081325,3892315606715947087957032311214,3971543769230211425550576261551,4040868417629307667988055333296,3922026173857911161597739407793,4011157856686458541390476351922,3852701531657929866203388451251,3892315612915062035000160426420,4050771931744475763144120211893,3931929687973079256753804286390,32129238419872409224308235301198263,4708143611087643188536600226204884147925507887962152704440,10225384981258663176892236027413526785121436222618910005689,18243686611517535381830027159321738590411758010,1045417887567339584087673761923824240171451,70157475927621364842152951620961866080333196368317,127614975214273275823576868114226682302,15577999904083731588509743625509311,3892315612915062041595351144896,1045417888541014099398050326985730058033601,1045415228705749342203498732358870035995074,75530796289643645501106762098318963578841927314400257327176134,8564166793420803048093654938728425091928103367,574723100131062676027248107208826841140151016480709064,426764392713056352966678985,8564177683784798918624673400602329491743906251,86239034462085451277301391204112160010615847393741,3525799527258447132141183703502,308303093241988962637879760,2476177510334664025948669974993,2337514919485463383940321647058,2525685431496448285460955175380,769333376291930731295465842116769893689016926120221141,19959772942531243344146863953222102,8564041564191484886412073676820866642938567127,2109703727635435256167126374873,156864482255269084122517870610877520349,51026192914497960570510285572036560941212741523194208768236008,297423351251339651318585833,164842446616102005132628977885848902124,32765309057824266590702,2139382853850607218198875576815,3723877189608089100496201882096,2466273990020326920764349258225,2525695107626038182919912757746,1312271049821390833731057080786521673439732,18012919148377662056769283984923125,3549170796561996278,3356829335104673694470191173848183147808438959808656902274882813827583]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 67065494505430829802873502069535677091121355477566422025197962818742803639035065649395210716465685593339379097301243858647683732028841210034728729648898981918027254486438494966356796056014626230149317425595196770252527514088775612774195365175258354038675963337507578951050402239750723827289000879644703286846316624319360357574763277552953802768961903236388845175040821719938577554001649278813222783556806092804774921019792558310982448332225488580169174737443105703627320353162943870280539263021301401339921215292190374909124274855525361382270432030739250479467726037935413524351243914014032165997152968387254098524001102548096149222378970304355732780146980889401625447194296953221112246164387123636825532565360302626649862275521140449391981617721206614948618588854073228934606122638530895864973641479951667388169679648025560138700851193726068882082014471233937034763474228982512883144872991154444103313077234134175744157236047648491879229777748522749239700012707383594287009935601818390265621931571729278012302905702867193232616706216662664857932922949957435466976363769230226883564556015790068802706578863461886278194674157278584037989317146267343206913915314944373893733969287711597254737217098251461684471615719209656725045257814907905154696088488992150462793546539712550057987235978398343478263693267405547964227667756563255709024218582821116813790741131271717113030406653948700655830754821271489379915412063183697227076200386026481818501333299481067406139510975994727491192640121404297756870645733679736447015348165428704709203949792024853096444490428319558287184531157614426073081094508013991471923985319624605662474592131783637323643784485783814947007208761355116850534073387312240499338440989328488180588113957129749558143333916820526588056524090815230690062584955115018205088221744481637473937486086593422463717381178430154498713431582010156379769685774201082451806195602795254594773259083065298863009155420928844780684014287083814907653855409664341888549742641995486244499210733002694104124811287433587951464482766078570127293474766070743800467647638187694572748842134116735035595208696366923161867367024233635476285600589127434665212841068884718885323436879073045375930033324788133614837873200744171215016594401619770049858977892329063769587960430093953455460546497137722651009448224138287510045017944378428345699114585688785680463349525689069996756482975127285787160139608406465066612022621642259002007037804545857663327905268789180517603911583112938760133791019855662226066403557226139221729608962415114328177114199917169851672130786074831346911661891132894442083983927860053540379630202449150984011169676882876327811021933225542228622376196991899596265641361482841333839887514385716526233660102546025548019461580133682226008170271033834227261079577472889045094541724464016526719429594548400951711827526453100968891646657151956408059699442282832597303501188532618342034774852407852340745122723728396758911185618703738727180077979851907257635072978563326156448887964886402476297866)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1017742977359174497359061725482584700300035361186454027,20690444833085301362648715664300556,68299575081490318496376755230811536358179126675962292615649810,156867484299498984165461861715700357651,31436620943808122165781,631603954388920033909855359428586725710358,10527225892466566420152198303323382833563572763,1901687487893935094991488358941,2337507670653596706383847397918,11107110601842811461836243899350617855316990498,37635645818847963879971,3773381491076774974134491945510,1045473720985308705425324419182185467091499,475120244689819433395427884,299841938616372116359256621,1339479017504862911887697150365171695229489,3050424501049752415786249099836,297422908529473087269968446,3356914911587036985711680342142642814805149353876402137191776235035219,3424323005777700191228558654651652852664201968623551643167406851889757,51628990855491551025518165351870747707463431832800469081660007,30992789678531565876379096182626920,5709671416650001142840271284736151547636488810,90988825515090559872449942478174841363192187198063,1355812570549071332159355348828938775304821,2436561008569273257502707358329,90989227168092828096227656559362887418101805095559,2831152788084158062348277229724559102096467049883610898116048376619878803042409101,116986263029307291246060154489382935186,5983569054037324665949932967802273172607441561488784890529,92816461026679633233982237732545716595471354436282,2387033727768998828933336570555,10884075942557275561019482563130647828408310461,31436548886215157979839,308303683627880109984094922,1248215940095051657335478030690127781386894068532058829,1355841814295224589920635538696361400605404,160191122354913103394714178018261080797,11151418072988325348231544622017760805120908003,3763492480381156550302202993380,20122368936631224314107737525557989,49017397747557235425115011714341862020612124546508105936018152,291385805829104797376518890,1350403942564537838235371818403174439131884,41523494387821772942477210107051216459342895569795176549207100020813404938,706468343837770768138352361939508886912299572096146188,28162468516676302071094283845235763995873560146589562333740857831620352819,1128489725964904090276232169194009876416680074611465018,8600633083084024076584565118245691,276872350007501119050226518,301053965632928879660014476,38569651987272094039908115166050382773616908400474941999487919,28383162620341113910107671927017950880862616212459325236809368494713117680,27499873915667673843350735452801486993878914071925687373722227455549250555,671434161168900195966602920151921822439402354599719919370637614079]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 39336730497059933517795776415197376170026670714727731523499127800456595946241808366457842255086618067084704266438907391587047737311212017709248320462861706704623591813827599839196352614904323950522607778325773935896799187785865062998176914257421234988265455794488246494617946408768068916956161178017115714202130915485948077219390540075883261270668070549587128920491664249575481424852733113754440065602517490537673475172198066676931869539395557811462929741463123799319431031527514899488818982734510121097310179334419741736440900086384803994211981923574785372046725517948752619547907462386643721623734426443893918496196414815402690997760039163602558408862688194250313904260244733631390473889914892456201689811687691128596097515105033774128168490113243585797493846594194071692122395217469694037684060972450772722990558649012100408635439238136467687519411427651109506515137364336506996089987552107650805909728888608652543208152970760509258811294924684920426275785475101031553826143220726128874281790128125522115875742358328420683063266449940337145128278181148869489878382072563006799038804860331262113205024287259260855103709006462265242311430114442289564495882971313709820777320274989157168189140168984993005357845156986790230021326405798141662849127896414507494146744198491212940552212882083624261780026804550725472020450955806183883321700706621604226494167115190199844948945639400362419266800793407704671928662825189793170886718370372184845997966157310852456981250795288037048133870921150151722058998618338153763251996880449098243713399862240147347277677856220407977493345818248385363042783271674458690910805152925355316972127514666032087238696244527053167491925587593851464575310227484125135361068841862987711057860501541171144634550245028197813486100703492422905423898479067162426790333576383244110949765234073819822042575401051572903395341438564363223470515530727948194083705135608360986400219970297627277496508731460191524866745345456011569836494322914966643710895908513018963523702610740457777788666227328774566794480762951758306937808267567433884329344614940627749538012049520969605257687125107911818567982864203874979594555225304696912197775105662154761063020458704265626902576224894531951555047693437906425517014954800014850223238140063956340592669519681190236134684607690543994345902689474338419139792266222259666436131766129826927766692659988138335595132290704928673310366117072992909132790352400482417233221004941340481301259261093635903289104268613859410830178155526743639945800776756324109883590034554548849219148534422487340507132507588244756398741931235633314143464208429392326521654215284227555481862995028881247830693330484605164737823823921725799136418443037737098988940428272565506184693354499591925928507730740388228776714224086953053556798209412261457044574326423565917752722194835040410917768658519008893069457949436424702949932256658743303894089636326569058399214914556062022419935599712460849393684554606424376611733001665209855058860845724203522222869329304161895400)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2337507665930563710560560651315,51628672045519331568547708128583010339770430254944669616348519,2387036154918914045417848610155,1045473723013787379295648540649696664755566,422945697301828875044042310281941846314420062582209256470179257760,422942081396894366767884395841857927052487465619779184308348296649,28383162620341113910104673655918175893318249284224994010511305486338661851,90989450153742150552549961546897899868923882118625,127827493440773581959762543306674923937916550118924197097215707674689037627100768620551679]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 29114951784136911123714778981247888514761856781746903767197591055340768137970903988103786730038405894223121094299840102822750374525907148880009050826659693304593983936310014967210378954503705832434433930698347067155484544649040256692988499651188057535292740644188227669836368945706742629583661833335282834640011480588324413775201180048871265868906009357848913025112290180869302104997158884325265702786373186623912057699596673034308622576407310578927183721158090665385045421500267416873513749914980964071698796963221594014791464734473977567481559776215211499533749039521110848650995157738153712180181892586239158444558453139797929022895485010137822204879788732265983728287766869610312430139351220579451962156167065663106763383054406810608047674892765117830130478220469666389143096415105188312934713908344684952345823127613010324474913362750243008859845294401924588209896407255827881036183755730606911298080327208846283561383000901094487711730405017311725109325168173451035770694660512614912105388860648062459931117669699960786081159678698914061267785370625751196822804248121533824486361710240240026197079304439933919823375833018071365935855891292291278584653044191299099374821413239193319369568787484427777253736549243626615931865472511205083765838271674002928989504080804421935177583055901202739984174248761521493461789654039633148984294333481562775232451977664472114760468182524181942013188906769534352428729868617493410732257143808142864919571919214033928403556074347520014167220411686122060448119497684394966690028739327071069064565931792556056026109865083750466674140158455589673335303329324214915780652282896271471786211596992811883002221915768777072890665617287039684784176320375720378567708326838249011542465001381269017085596912449581664282103855861502012839854791582616983340599247760800943287435571723199000285101533994567592944371157511962503234869145704691631300326386101624368549405491064270690610786694170501605414233804619356505835845467889155239027646079584388305401004201666023260985778532436515272526526478206424605894239527596188115689324709059408629498513940128258103165917124237555563398121702276348799709424871746509634067160461555158999381977135828456395331063416715214162357255364923141679599596402286538099351784381929764764603811953248886415298758707363768644668750931656672139865033620070085417829164608739855060692577890869800872411617659842902175144978812064542805633191513175796893252391092757864988024211134144565734734167515289148008367287847561070958888002882850976205109202212352599102369654953855616539853767762586530973754153720448198536529807355135738386490111424200743398146784144047645940449399357470047384938404450724856756957001707441321472123877961523966316994210072653181836936356612038282394687381404386788)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [1285033838554064409278150461741879756070553,152370109874884235514584720543080860936445150568090,769333376514938183280772073532127076415500541180026523,769333375979720298516037118135269837871939865036496540,264782354121709476276444830,301054999191141112865398431,461828407164722774384025248,19148862829528684590510480895778465,454574852247034997724978850,1267801733813949064304158613155,162184477422205975481192584299027635876,2198842669479695075289219243685,10385851615280202633383372511420070,10385851610444499300870662751723175,1045404594313766638322160378827955897507496,85080896432375420562882314983457562281,143574068497001461475301993630702509739,84415795567515961472821514555293179564,112909565666949860211867675157979405747067608571567,124236203214690940100156617822187967494631274520240,8337350473814736144577240628761173871848037924311803305649,345599705576679450970248685269111218517635137925245470961431686599106299207346,2466261898843615327814699458228,160190554318697226955851508165967355574,165506167989909960657036322374332456632,10304702135972683325216325318254266,2545513032424336043826134097596,154208947208025482438221193285231320836,1267801731894731082500184088326,301054999299234111460876039,270827720116710870238633736,18986355939303434069415758684757780,669752798192495387308341656812273738719007,93911471977828523793493733342689349165479630249764,36749859820935689576234,85080409486188720408187519901994622764,1285060426521840917223159052494453521686322,706470171562447216413640861789610167044150202883645238,286547594045691218167340855,166173459780896683451999504693614681935,90989450219106941139921722680560866393247119843156,20203617475326897378009158395109314,2545513033014703918377827082179,221259253295808386007867333,3783299521305122770053356265414,11329998275099575451470603647617672799900934090,93911471977828522657658952227578176905793166942158,37634672962157171810256,222469359995293901565763537,10750233357081648259455458907449263346312814548,10385831803403281015463050269532119,20690494353107233696700559842615256,88066090088961827920267897760843994341866429489114,270827720116710869164892123,618748283204760743944977408462853621325039173721366730402313740255,10385831787681637027841510403776480,3723878398533872699523302989801,924955161809826997618558896934771811892736100497825775,11374741344233143026665970424520516869722546162,232139436386788674066751475,20852803126980523401078909984088054,1350403942564537838235371818387785034735607,30506011848043778176238358417940472,297423793991242609478180857,169492148205331934383650076477307756542,304677644092602646525288447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 101791635871674705052278329531482997268034380968503667327719494349785597634454647439802763798386491601466281287494106768834568788409293179128345317080195903482847101781919768475043555712210509463785729139595477967035442690960247206336744149647134500856766941847625990387661661090837148880882465432957245986151659284348155002665559846528335499561157921050129503676291606406263648525623410136937182957331245279657228948971812543570882319183232465602943120384554382959896142368422529828892309819533685763696511350769345391063431900275942445483022306887744051734794079783005736519094432876817532945411040836061421583282246829878439508085322749180817947066640850409996651612476690981258923262377424785867722987383910647471168959755619611879561599323228678481042541044738609155348446099334816237385465516588827812901235551703193977053884585197036508288150941632410194321767462440694374329048202324023321854595672321445387089171978446105982013801670057608884510414442436629010996028667704645776313029691266809730818170382059226667384088329178105191694763743379275165985159249241843585365176628103644993442647556152865596650283949970460208810370431407831980091108866090285918104484933361669378337701105562787926655733982573531235953720525552051544511854222525224453436267824344831877010994982767840883859759620606550650068508883306010986280261298160506556115364135008761950376776027733173134776300999848297100776616333874526013177212588129416854358483440283085565052589617090868667992596712822049107111260123128737331101558451775555969327156654474303460810888233917394326289383100892799783631123191941694519503026195810080777092639733806890324903682165929941338031435241983005448663918123402870064293538609793162299967461301805744711893066091979626997740601551087263345436414027550417143134333310522447173105184501704798919600609960419593542527253442009873179088649550589224872515103699266089458938475787460817179989568870167355536247212886529136604233944804240929786453677697206804234803333427652912984228872959675769420279797750622297160202593461067184898505402033895379654653104074769198870984624786927913654661008790423270193330946013243049147395769913309238761398514960841847454513704660305200423076301677490643282607968200843533736423678549598588856630109755296053930539675002348696900403331044344782405394193711545302137781889230966557801621157659735189568530172741278493879718169838616158178257469100648572043646058500510662874180709036930891210906097299298447202361385868961144777796976265002029924004610570677499150992091970579586587308236693855826395476924061226371304162499573000577029417741121481374613561449499225072070345221788637136203190063309734392952048281510087156385971213415148157170077190239617885491609024794246450625022278823929740262536527197293921688236896006024218726063952196844445303680740840895259529970620749736441077256767231462673743448403098437394591669070122153763817183843157038052280818795223761298252378634599730478664278316156233900589497181590332389637288774042428195999007192670679687953082569600850295862994392537072079902916965239777108464256681030073501866388718330317080)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [85080734143383199721626390246577938433,1312287004127529645686165697612793291743234,232137075798055372184133635,169492148205331934383848276646917316614,19554303001731214255016497054392327,574732601452948053571295941898314931421609896003706888,2387034944959824541289252134923,763344508180630834655385001966662034679285515376664610,51629137975060916522983240666920293275096801069029941017092288,11240925961405122494493962567966579992288174306,11463955215389638380991358274294269773209706728,6179764378841642654581004851449752304142247408101702770924,422945898291699028157304569047793208090758051163197042869390320013,9456561425934105945314423133024649737990873490,670544267280027611776701462178205824642844554387825048,422945898291699028157616904707807058346952297621252462018213224897,28383418767815462409540730238538179794434509526592583229093683004911690239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7665289683659708335409762850571751093339588369473716604222002042906337219363909472454542612522522856284567828116529378028099567893953695309217816695982334648894995684094035184751460307108053182863771024156860168089457992282928059020061012666146270298293166679473403737925551636800806182465721846169287175398528867705362474758210485939876707475084573063025442359004348735555167545609172215129592336536297499440588284749435433426665977312341489805789065074288210052532676362949276092198057879662230051159862699149215109552132621311117576813616882612592970218317588590784369205411048333865328715361601166203958590490512768269230753244311955021923105256816376663414455496457774137469327230745010044374369900018509489722266048611004584268905521252151913166131036819224755589960477308904018518892182148093211425621644980398494957821911820170090131996165572070717829608881283892602979532631080219642056961081373454346664246116371120672519791816434001806117892108063692943983774242221950731818065579166691365544323133939770432655890602066386015905374415429675169169518597096286903559826400572614949728312950112546366591162141674846164116616739570099434668260121006796335648850951733430068044938874765637956502109858082481258112864926991120996028158621748898628091326976340308938162200716148535266850738431456595805848787522147942324198704516382085320040074977729220100637618659190402933896970766361066922226230369366673431934058965374476211294449266886493792677901299754977794567132991292081266271532053119031543606246807474732142885502832637725486969461289253446543505131951338522743930682374181532504226836449030688761766962124413947781517875901571826651624077155931900397909091918107782445524443149456361729444942549858603058562008252611611489243655443373527893986444510393190734126617947430716089085167444661614788321638863566050527258126701140330151847842015467515389570237044642808204851395027696350645588033931612537412304089298927734715319238493895512016744440294291101438122079195991089476096666487740783841577488511808598480777475421619214180814983378834121671244070916923135105256694216908477915023371602742055156676706065161601876177777412197574555573344708540460884279934618432573789995830599922226470477148100461692494805825365779424233234761842548493418549875881282147606826998421812396641203984296776959085997034472231378444693119971260123848675828186146757722869503045828760613404913861946650835944123884459577747493890972973005047821332730463199239513033929109613607785587680827285657687679915270155106726643033645121743325076308710135341803507335430049740850347915151719118001897754771560543486975442118680453980032830261701111660870573257040965727648458968014178403797990056133349996167485040902028514214366895931272150946594144761761274894746365417394990383782231170862102391702323481166)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2476177509301538271429877998373,6302385006721303286496977620473666190403586845764465501074,151547569677857747807202127920254722963,19960278077684648135623458087248788,3723877190198438969443599295384,11107023481581511667431171759137593559590380442,279289906697023172663288732,422944693210810380726040521415960883009160460372178900272411583396,1399389981893169627501668794509896597676968,37339579100173347759018,32765363096623896241068,84415795567515961472821507958223414190,20528066657188818277861102981227445,2337507670653596796545680417720,168832158963307725216412276643376145338,85080734143383199721572292067951682491,85080896155065975120181635654026568638,2416735833167969238120587764672,769333375979720298516036959642674820280821637434352577,769333375756538618635797218271734707495815306349421506,93911471977828522657658952227578176896994658001859,232141652212086035491201988,8564509849892312196284644837253087492099285959,372367009952535209028395985,19148496369050663838468216095908818,19148496369051549390270145211278291,19067366733056565541563028217406420,19148496369051549282183754154386389,33650104151658129171414,34535439787401395217367,291379459914890260707156952,291386101679608872731812825,291379459914956231404823514,284125905177403645358384091,291386101247263308504245212,291386101787695263788704733,247858130048466844135072734,232136929016888057851683807,232141356775963674126197728,769333376514938183280771915039532058824382313577882593,232136929088963244075656162,276872349863381510915498979,232141651671449569433363428,127614163670267267549047601204593566693,3882412092010411124847150113766,3931929693581826335843115082727,3852701531067561998249571132392,475136182460442759760323561,479971885738901276459148266,2227012525820011643289798237221891917784043,127614488228435007823202363516091769836,127614488347291760180426065305875260397,19067366730638566166198817048110062,152213238994951065304191844542431241199,127620167996461131911213189365128111088,232132205263138170349200369,19878663114784633073274879135327218,160191121988451413348621129185427334131,20284311306857666481753824161047540,19148862829528684230178511718327285,276872349863344127520154614,1285033838554064405650487433075043377488887,156867484091520222305033430161469875192,706470171562447216413640861789610166972085984663348217,34978161645170424456186,1045421876955326675546151443827780260144123,18986355939303433889258554485253116,232135009168210983774364669,160187552244745882390460400270497424382,2466273990020272877568820814847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 69002888072338504029157828623301329022213687006173010964914650625991528731910548828109297678050405485931929920168064156280442002366457635444582033839332246860436404698215705883610269547673487924067109862336461624705722745759662321157445733029128642817790690460920639829747280430486945626430214944981375613914340172263289760676509721920785242524667005241856824229290604844852479832226456926168453374017139702912900693282879045190853335618284871295936381009399258914121306495486972305822235052887406198470432411809395598403541218689812558915447456267737861081948461424361872513965642160203338920041286491555762466169382449916242780588302654976479445727310485930899997410906728771783162546104482670438869494223079913704173314839976369329959516591824519151287265446002068029248478157053332713454565115416471956732381653373717907447094965533912086193907911738715948970335483124927501466245442723549744042653088073509617384097682649755467624084995887963007886631291345557205828217519920122245321089144565349313193196921453996564800710144584741822392940751244911857873322856910545922207387266588857883011873465069969691957094170670689569646977040864550401645943284109977106563262740105678419424269754414562906771055032059907948636639633705489522115692865646061817425728041099762304954263722225647491585160394722833470295486332340075421308821102508388818490398648524458350833655786290092291997192679635309249372370251048959336600445774935280128927230779611949822203140039587717879523254524233117922225214871896775255793721474980262301211657060131003255382962331827281754488088965477187002113098673199839564919596697006317958373069847639652407555633396283457074040197457199479735979480664994661876137348008954239582490558986572853176295499649075215833096497353296655492180276537562683383063036521951955589048064098242490013355600130956769416641822566889119971270429799557086743425325434899328928729472209456796525663384147348582716961405416779718119739375213504623941101626644764778925843529538307503874078894287199947612071096407382142680594248463781084170263384458793002310946903980571630707658561941635621092750397126679585073772453405071292915744714985632325595563853706347650671105159819053817743997554474609764381723832143723486948673202270511333184035546141252434602209813712544869633869773432346102490798520814505724402767589011350691863937223190808772263530153163210618200648828209367023974712581286731070516371788858414718247717238631942123853974719194231472506554159492593851415690174830620032749533577217648713231236888231890231644633540707695501461405682692162247035628567690960766193076054393008123466305861267664362815312759618599510432003661422995150739393328552906281239560517292769405264448024231707543805432457428715268154349700537917558525890798921946107252801662249761078326239193474181952168183467433856482386288879267096181263389174430789534763347429196397744621455705181246192815870826537836220514027565221196315524276278963996994994687944599112566119521480888233998357999956947858184432862606771899218016558212147453410467646720643624007078671016101850521326019262935515226716881944113616812760)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [15577900838654786720336648629003265,473927257325489637652702210,479971886423562783526233091,470300479866645750128583684,484807589702021300225057798,493270070511390095652692999,478762960676014545556218888,470300479938712141333275658,475136183217170658032100363,3922026174300831204135430169612,2270491568369928514640777886967934911652878,15577940457572337426774320805454863,493270070889756234952483857,15577940472081513693895267054527506,16949611782730574608389738698751146636236432407,127614163808926223946007111551636612121,8564041556880811969901554489672825284503675931,127612865457386420790940138070851331100,1851263690213724078240344193877598519567390,124236203339915516146678330629225439811108728382496,42187464059653253292266685213514553041703345669393824557484668083239691297,127616192158830149749253019072460203043,13782905963209673726835232351359956897903191080,34535439787402737394729,165508683375167337294772764128053961773,1257893368645937798705734525999,127614975194466234899862878536487806001,9220067906450640319957992560607993920520279502844312462386,2387025271191850134064002114612,3050356800613450082207563686966,422939670891748262936035626785858505924464961035207708143374345274,769331915013300852377853711354699342541362656839902353,4540037476810335382,1845480773617672401754230224594607186276785317940806337819141313619128863275263156,2436557382677474330521583985845,50624041492795752290351683736433016197075957202492247220692303,51628990855487166297598719992546652334992164484092678729147813,127615543131651743604025664341034870182,2139382857244862179753859851687,28383405301009379585744717428612860926402060382283583599204944545676830191,93912587298241928756450210421492854818925686302202,1823226075074602304589435376269247063331575660093576912787480923286191159965132287]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 32329467732497182815973137150259245256765413277625122652500180663513174903897239573937618758348629199484421129240986816490546675318592523964897251318702400745209762344917529290783126683342241199751088045391188679389562318609255630728089557196326079086201114210599805104160888241098447283604308786137914042925326027347448980784187661297034594875078542608650452304383054914990812612239869883308292929604059743735085756223481473703513382728612027083841431956637203419389223547943926341544389714902130091497154076772505378571037991319136428150116717404394983211222970507642636666108158590099469732560626303443166654896963092823536010885656806975475931899657718619335506440012533462674456597539671612656177626988464445023430867061350581825741215923106916698521860263570855822535636276773206852170311456770625505552173196428513034087831179184400428584197745520994990551749143979510837035963341450282775164028388085743842164778575851502277804814870277636982346388677816645670849261575569139348048456941487319113941038420027443279593135055967622934459281687145945867834791587626633436932254301449453336359842297598835567425457557028555539659770435163278798454255904717873564430768687258522669441467357153547282017989842377713276070998172667594093576057261951385873340927549927423861034119978449178419935751065305305828441364047127851329287516414526990179105423066395697426504336523037944858911923010229828895586937389618718180213672879744672689272380404893544056056167934583355263685103621155353738996854864655939593394712739032564917184029332197421147851610813467005083131380352182103272113785596154317548247893653426665206546055032468229455666200658028269315782047150180146501835599055013165066398576377902225017067888583288964395575238871421807823921840805159121313554258315424789848272859339298725489535996362330237832411835597633057453454020976313783478329449078720083580363258356234482320283490763745024678095851224435759711361929925304551523147554887546466207715887063713886281394276056891147536144690443151277329693581960486371518535513956441143422785849840056648767397478723197624926097244893344513770906994343606263643694548614815874253043049410998300982781589287193219129373130209443377210203838300170167144414146755496363548849907376353248014753203318226299803348801619657325372631798228312576672061949238824668889156193897148439581058958333911106629247185734683221427725714581829757558685167972628579235495165534353114396717182704800325159237965273333342694232072030982667918248206793896351517623941274078492483096553351826865878980146573204743967878175928898430129060425850322789821442792060458174907270925922098553819810958929563984425299276137723409014995071940371444226139506222377159569609096980659969177420110789288924329581329667512829732700429694606926623558186630421318909639955951978794021981605328597671580883378735408070985968582688363127818615131568005988445261754373428871275574293398479154553061292458545072459423807225126962518842890)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3783299521305050683868794791532,304677643065920479614215790,2466261898843615327806377961076,276876482906941517497280119,301058836402119036642305656,20203548137384151657264068176782974,1350403942564537838235371602210602991920767,1260188560972755987760609849129765218289832217084208772,156867727846904408840717657774124082822,769322778442371256280042510987800435287504720793740937,3050356800170584100454366062219,686227028780653510803186711072494817289761571166081326634721126035,1383056430065866143978345153800734400063124,137389718092242484092017103567390354824718275880604,3783299521305122719464814519968,305895129976396709213677217,33945864616762796943013,36454369591613561251495,6302292200999905342353753183551844722357287614620085036714,301056327482821820817909425,3050435381382128947448821458667,34536232493511633544940,305892768649011490688345843,86239034614556544972368269261427022335432602330872,3109815400085126236027799709435,301056475002731210129549053,7356553321449185256681864064077077562549596188938164938495,253228319048638126180440218127293556487,20203528323086868904244343497303821,301056475002685020172199694,304677641894839429151237910,299846663288856344757544727,10527149665894360944619353851074914579057616683,127614488327484718076012353224356013868,939920938665287537254323738102280720929023018298418989,152212184289844637297502894512967919423,28337495925805704816449,4129890080385985850172920407874,284125167235591924536387396,232137667174925385668241221,769331914254901285073773985941187677735599741630457670,257532193476997654453528391,152370109874884238597837798885914969079701515839315,2476164203737996115334505768788,6302382017585882362294930942064119217314036439545994848100,2169128477774836288903786932069,3763492480381408793662777599849,1140462346842608420701363987633647313319618223163615082,2085377960764937990516702100525053004621675,15577900838656557824017485021882220,282921259470834682499704685,10304702135972683361238519361873780,691536856232048327217488581724272520570742,85080896432379053391773967959612073850,19797969284462789176591503024596860,8564183137609780959860970608509609967591663489,257529536695491077269890946,252695752418821783437715331,310728323831066863507351428,232139880567951265929504645,286549217142820971910408070,301056917940715560309368711,93912765595280592770414008664474217337734714140553,305893211514984435713845131,310731276336972357424916364,133602992210154540225401325360999573390,2327604146206774641489642268559,156864482255263037131804135680908863376,19148862845247819802993957906950033,310731571556935130815670162,2287990064949570415098832365459,93912587189319004525428876378728036150841860859797,152213888160808981061033581854731544470,286547593829342485469865879,305893211316826052109543320,286549217611371267902941081,86238945395231562683280108851854812062137321957274,301056917670499582667138971,165508683375174589669098846564892288924,84777309866303223889590357595768881194033236420509,9858089187678143806389654054761447270598977438,281713514260855157166188448,1267796896192209237516976695210,93912854798261386892926418117964936458619638294452,1350403942564537833399225727999505953957814,36750094003724708784056,4090307436956430621619302410171,89893234750010361666028666680383597734814069827520,1219712916790592719588765359181603856689093,15578742755162507074169944195606470,163511271310933197108482555917449045959,1339501616571578711668796833087041988208587,257528799204030498663409613,706454823832560965464904490793746548788965053176358862,10142403245062212829655950536353746,162184964378319168934331497541705017299,6032608919385076403042938861662975744164170116131490015189,2416744297862550051749718403032,163514841351775775617445062872111359963,1274144802812643882748791214176880286902240,10348792708290509262703721594113902437301921763,1377615235427587852489939749086010745563111,10973213565207843185792327106091490842817603561,92449836536009145995266222005045585132077001484269,168166490329621388378151885226412877809,8564041564191890564323170133815829575280175090,1372183345871641846149978780959804900026360,51629064364377793236008325607683638021552141843465195798964219,23193322498919259922873276086759415528253377634682083529437946072442175907756953249791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 33400889610674739781592151894130873929599052097543368928924614041668286129838829407185159852364223560937723227300733092492739397252775428250729974139372550508922256697942592300874946960255202516853157274126205920585295642454277477874588149511053037910415300427255602720874004596301378825859566911308978235365299408908313351096943297680160520886607585789843374917109332525646340013406058476512670832540034159926215015420335269935432437336623580239521319534770364455699944415897662967877185975887843378206629028183852030575459903030785147668100125497579089420893930717410822467735155200226132448244547572387048334299969234699075986170069986298518796408362938505806536442525457935252466698528898086186648666736786293330352327976034735554357304830089732052178418691710342309019213054566146963202519763931440036112905809206194812623100175493514710932601214423231266745774383505509710163200424879459540256342319338354746815524786473713731032824341284005730824758119671909018569533729325201285236869485159012121227751825643913412399099109891376881354664466776997012242474221518868314606144872004708035646017996318705540755915282825416226632843887801769314672183368227226746807639307685423771791534564128823074987274276442868528355487471148002866716443646757975940556739939553880198053036421052382890256774576557026527307479985759102806957209782694477577873854000374188713004979693073284020130021636297907746854331676597762515632534507102370933622010388232769790957130199074193088741179468637622234162331330985520686827364790060650098404320891206095072235845651005433128772673945957865370581670275354580710588653026994804214518849080420444949134041500938515047444294046392694444059969082486354888812986243928543849716672812595343043582176772269495030267247760829899969171340643500829139407734589039727311052674494042497711271451357716519157928292047658318042688186136578640932843407850612318174931943081042352512568416192714684220751664080939638030952659717318319841722269675306265605214414694899522511794096605296026673959743555659528478295670289307487363871426544362735307820049562118039095299294413079374986333849713452947547887355185649220674815731136572917986311415115637013150705167177765143852901798640405597740589992279890940986631981450953320800175613232154700201728961729933009594154734065961870162213749962931013328288408196778784199572719494195791885968225553231675756024714543885392742359289535325127546758463891016088490617254942472816438488359461714257420974941226533216972995707842522897403907258946963940791230112101241158978410244240384153945553128462753949700353054304698143071728545043430815049168239553465092091126641784101793563984762621919134409414550403752400137110031929020512412379581310826775898315734996727812768136949804037885639075683354395024591953525316676917494632600209938199076748686074205092092834616635042264153087626627163042854725376334233925718923052943249795533675790840367777544597156222393787112085836059344818261793616471770638720857960349547500603468057248683146320896374380693244516548843669352163481316884075579948385624492032898982582648129102031948432071519926039088254284177534676185718134577236515317956959498732903755526243885447621094152742637869432437671409158419084583006071915376898621792744727331512117039631354886686939725840087096822277365851604116886418727305941195474363634071907038235502257218442712183610352770111896457807323406987137454249264601104615370780183313)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6302292200999905331462058985961440261060167322750653081635,51628377710591224475201074267282993097342033793666664531011628,49017397738574481209791742496342607249233917529900457477449781,31436620939409270352324,11463802731668520812390448199214511732290431430,93911471977828523874603547791705990172061803522504,769322778442371258940770380059939079569617057333160393,3464764571885340039437184009579559550224627196450865598690858345212362,3050435381234500951667375221195,33798380764743577283020,372367600248345565317441997,18580588902568777445043960794196430,504136972703367413351164367,16227829388544741314287502966663632,2270491568369948395426176651499685711358417,30911660040112826115123107255888338,1203380027792732249464982417380040250894803,16771205819812777227801022879683584225466165716,76737593905567785562460134687906971504433747859747753749162454,93911472146629182361914691781622908693842738063831,93911472146631840817906261613368716307963298752985,769322778442414831701195795986653526422965652819323354,2270491568369928554535624974045293495232988,93911471977828522495102551647965460281301065312733,93911471977828522495102551647965460294496815458782,93911471977828522495102551652835977201703556786655,470665931771575519280796381831179931131405556508340745606011496928,769322778442371256279880103100131574776792838551611873,769322778442371256279880103140027750245640483109382626,769322778442371256279880103140027750245640483109644771,769322778442371256279880103140032325722768489342872036,769322778442371256279880103100132460328594770351466981,769322778442371256279880103132774195327952706450598374,51628377710591224475195626426017660916161795026090913883269607,57454337374459902255956589579001486147498769422676460422343144,41634798685619001463649346735877585453425434637845497450832946699166067179,76737593905567785562460135352926528454864037533521177828698604,9367382068550755073542496910134979579613959387930357443053,76737593905567785562460135352926627492483556263646531343919598,51628377710591224475195628419129339280492320165530865266108911,51628377770457621078755510285908996606716190246861713643448816,82964478827071372880185237794917392977582890336129523482143217,19064343255906102682353719232387615246470825213195146505551440276221717540838560803314,447628867969078634690626813275374590063537957073562476568423705075,130089346144045516719658412369343649590618891495924,86237161106921334563249358769065991520555785136632,198946659071889865451898198448792007832196268852261810579732717122028947574918579831122427,422945496140325219357947347632451230511338186706240137076195469820,9318147621066057212337444884538879891071887600871053601279]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1869895664361060780337768767312286020698737615066862864491765222103885316976053892492060450780763598872735938151476456898104477626864113042076201517444999812344005250747508202235260083842377316350118659713246294789233692819667628526213455313843731928804210788613707581232036645102868496975653349984535733057391869454299358060432272999376769579280896790494275022759101424271590710078069636637633545207864732444506926064072848526748153266485244150303147399449762081959419230933406800923237529904679225975190965455738867126867321071941392302341810550894220072084416567804105401864080579096914799450200641060991252758057989162810009399439465363706495516821945175144649102507282728745720181074451370416747975612076723231612317494641715193024406844303602962029906653953685027988152049778319919336600990567664760914694453222083794885814074604569238611730084098219757912666083066252912273819655799488858479987804847342726892089806236475808006158192648455619589249768024193455719018260899528880076033725085061996596187719433474913859970645891890114324082499002034472931880409020910592574734345860231930903786974979561611058877842889005533760769994178745752403307921515113340584901179272368439124224480915392927733693563504970787577277983993937963393402257955489903927897345084173168084337556701895170071293732660899164998863790374451500494942127046749114167302196864299372290852822131703129310138845716253371485479856889611813645010441810860000317847474106107627301303009865116527760410289495592798937331009450497767194366880113490828004070495358267338770987380263733741769499457540630989820964193591330596714626912150846444546357249447754755776374223521883531562738172757161549463045437443019222396649846690588238186000689386895316833458921918169606433616336478235767681803815027438881515420927065676505999985299564034825655867594024983964504159440253718575369526040993960431390203012213384704845617613925432749719284559964939795003331544930190598663837818454556451379304557729242007780684820134522644610200682591543751889741808044793001588137222045544917749262871880905016595442926402701956874904689708843928853133974152488685813425451968926517406543328548960874883948045956393047656896767785583515498987579519367868713393860942568429379411784798006673426324393895968651959419408360112085573729739163926142113675903770565346118340795915652962918450714717702268778937693549929334784713719730176332682361545949821559512412720117848788485637234305697630590248432618535614346645974159212816021971817150124343189953734035379493768221280871607470658021020508175914008378305656496945443036449682940829941330088450913186292367438376509689846511740998532363573419957688266778583537065583016428288474772746819827970688202639123106903076289704186224772395007881549698133505336596348795985425584983964339826334169619321036437255971577456980649671051743135978681550662392509030088838304867171971780847186410540249161463611256789965677824390237573426995399636342011488517021909600133789202604133843420)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [93911471977828523955733166861285084038417249249815,1246936172300125031148315605179259645078043,712555101697792807477576851667110455363867728756476985518257023523,127827250607162053743574748606570491385945315092405518338674162561747875546485298824522286,79098477787631419938278135422956743220,86237161106910700739283079442082941208058637199926,28383162620341114008214319093938489439151776577610000529906084842681969209,1361286332165999206117646693102463546174014,165507466064124594363492969665850124894,11463802731668520812390448199214524929651550981,11463802731668520812390449970966658129339919294,5983548104508639535768548356623111882229418132915501837247,15603749381511398315919726785805854386075780751649849347270801211275051069493598104538,28383068260527778882817499642122800697161436740810019396274173871903615997,28383000808003156729034672256262095120652633422454611280106641354357255167]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1198440850038726943774941465590665156785333922350996731833900063718108708600182005322818598065647567375837052332574984626561631048942627774783426443181102300270949211729834825618958862378899282325662577985468934005294767657000669943142247242545362795596289189091400438127045634336398407307269670126450498230479008083040317789626854441272265547449270570425509021210993046118294309536220552949027142578672931749718824254087205242240334600967896472936051720182070685051557995054084005521702674101769111107058130779158581257912681562929017439854612331092503976961813519602411363814860282959630513094712856901305658012405560109613305006171276317571744079183479254964411543347682566086819275590495485285515727673853061349575043500844492417343080018109794492491555162533988850129838839396908237063723681357993449621352766557339831572384998928708634328568265245622568579208230506118964128892686974475653808737028339318130345404835616256793949877790055042862561471981578992078404935259112299287045609950126546598725650582873073771237819676625835645535638145116557817977736344306520482105569762406359662772403459504376891569516376489661579450304954880828260663131872517167909435772200163512675645964741027091063502091172090265562324662372927394625104538222587512455203569892968425539284041625198229055733238671937254331724926768459568237282329467487953807162588012465692673269626167775975940196645570554791525188071416121163624331167048717063206488267300550992923953577595071844294883983598353565897244893694584207829565867652290245177326315381020629393055985063936842994308905160094236543533342833631368029792836363793165893483409587607390915842217616411900879887639727236677715484588073091134289707613290444915759785535444578641259162478830669385581292103645901144391891914843189045037460959878934394282094373860799331846818534477517550091962347471164105173347722335308898329426403254743937048060113842786747150142694375417490570306516264960604788140742602919531459038544091125028292296414638195313942982609076546262493028998303207099029735964978725091798734690904996037479822678365413480054740097451390834865192809003922673817102146060214721934149108435859947163702322607453641061567275320809855873510988865717277623781377429570784259661107516667016410668855829523138174184043644182792707316388113659326756334719762131549072528588085973921570665537908130664240649706687262176611620576353796898452554612585783367883945309330631506722873472665543475887585170516122427934686544105780968362204781978336038437690416912498308348167323126813250126816918606570657110589826350019457331859235578457833384033118932338642350596237927812984038269898045226590608018663388692381666811548013451248674037461756138730604145490002057095026782748718071572912132358650794862387139626851667545570490687148542017)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [11463802731668520812390448199214511733364534400,93911695159511063300503246384282914200906242501813,422944692671216286530688287356474760594953545521316143143020965375]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 341381877097447737650815951054071668105269079983621687649767490427063967118662510576635866888552396722050340027596074999284322601681816560921335870948941055862485668506292594914979172355091906748225566551710289130357522185689703846841433987844479250706896820780395584229682461017288013680138933960015879980346406432859900985461833281581385373909130069966491465119113896735964045061066197281258815831665899678108679165331343348669085838105867693329167563551912033355433541870844045615759608632305608665809711568527220736863708356440564716686428536149238661439537353522922958731366439703655986511867666972869256829684765107507175403931602727244727801999319782408811238625827311185693314766695897228191593839470651084878183225642973778502265533132871010971833933676344649326238693285294597366650953179506681332026046475770615193415568869549427573119495774382825484277091789486599264833960733417369536158813163702210891641793290892454947176651368010630746273842036801818415513928099801227048147434238519164947555094594602910232619285940574375076694306186030925447019668725253933347574579639871263645247268649235098453995205322296626608575205805364332987974082368123602825987540366546945176790267336788024261293901693513568535145890041047232866588953668666576626082680027953375072480662530193635601031206150159553055921982415661876136601482606328942452360301529327619683556958044997497582621466909936258517546942312676572081724017171907097694476596838418321827501693673570669086695261642840679474564634715371351902623934661173674012197669126181979296339477331177601449460841952870989483555658200450761483874574943936422663377458328440939643085826525225968294427850315279954034912458282084478904253246078031867598024717459572239496875132865701441861947518562707042904474055010555950488790097316646658590445857592733815783836709690396693722790206501740121265216807210199089346243939658170280675650726544959389527585813207552260052606409312628605406267263924455759934959085713985055029880159560849749623372521240365210445708658199478809130448429886838743538856862216467312781442336015320842843976030844400997562360137447758770280169070185815077402678650728537548866272585860411550298691161801309214724840897646386318348421270536978529615738908185916328729566794167601201779706236879831839356804030045435663977333348183935835676202431310963699206377316563393601334940264275332177665904202695570593649208321439413007972878668328460176242050609940119192281527434300570794142611731649660882661704619505927370514752421740256541488098157765560016277163015355032598356342208018194504080540104392647317372269645738544336855237997530492908177818538534427973438712851845017444385233766919998872250820491489233483353031188029660246005)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1399389981893129981981255883693177701707509]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 246 s15 11776 (Replay.Compact.unpack 246 11776 42319699603513180447791413422673589036185361565493429732398776176013749338255230972595977810722151810158371546553348503015488711911821633534544496740321832786383748466187371754864331251000731968695864934182370043987262915900995654610999438774260891573504680888577325465728712699735398090370044100046923817861498654719919641475757478803910000978429846166085238376127153763204150184865502605106456692831463309423756162613592906881920339180186391102817941848856072171727665143981982448217927729962203735211053364606868746343671369759540846336377892804891902048133263280398334121069965281364381113436285535095566310420845584340424356270923128967851250239920368891961869722391523510220731112423465799038958866116430842383601668646544620529693932994690013125716335388006003617939619206472961409543907064724212022487561342967517038992426179609665905451425595205951393567337983884498501806061128039277587196018519578955342399634219090907593771619201765951527295005448888046434885342705626037369362644927523007342744774880083680994262832426384177667798556472658529743840312334693771088702539654224080655207309785594302048618463525656192932403783119321131835883295620898837635886818374475936657035388028796252365204355649664545561307096059985271951316082494070585140007289663129183219992787935648507198773242853372562247421)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178501592337520581971511939126373098765444875929761694352819512565301248 := by
  have h := step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))) 12021
  rw [show get s16 12021 = 231584178501592337520581971511939126373098765444875929761694352819512565301248 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have bit9 : assign z 63 = true := by
    have eq : assign z 63 = true ↔ Seen z 62 0 := cell (x:=62) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178501592337520581971511939126373098765444875929761694352819512565301248 : Nat).testBit i → i=41 ∨ i=53 ∨ i=64 ∨ i=112 ∨ i=127 ∨ i=157 ∨ i=183 ∨ i=192 ∨ i=224 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178501592337520581971511939126373098765444875929761694352819512565301248 : Nat) < 2^k := lt_of_lt_of_le (show (231584178501592337520581971511939126373098765444875929761694352819512565301248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178501592337520581971511939126373098765444875929761694352819512565301248 : Nat).testBit i.val → i.val=41 ∨ i.val=53 ∨ i.val=64 ∨ i.val=112 ∨ i.val=127 ∨ i.val=157 ∨ i.val=183 ∨ i.val=192 ∨ i.val=224 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
