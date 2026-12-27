import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (.fork (leaf 9329221763) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 9866109059)))) (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 10939949187))) (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (.fork (leaf 20341569134595) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (.fork (leaf 20342374440963) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 39033266823171) (leaf 39033669476355)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 109410601984131) (leaf 109411004637315))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164741)))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40134926082057)) (.fork (leaf 79791760605869319544422404) (leaf 84122371432581))) (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))) (.fork (.fork (leaf 6198790635083801870468) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932)))) (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 15944059559941)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 24740957921293)) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 81000834017446539126980612)) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552835717)) (.fork (leaf 6346382602072256233604) (leaf 7526974222789667537028))) (.fork (.fork (leaf 7527046286980775231620) (leaf 1171471)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938927759)) (.fork (leaf 7600770206283894702214) (leaf 7600842263877932630150))) (.fork (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 88520417992841)) (.fork (leaf 97316511015049) (leaf 114908697059465))) (.fork (.fork (leaf 88520417976457) (leaf 6493974569610265067656)) (.fork (leaf 7674566190327676371080) (.fork (leaf 7674638247921714299016) (leaf 7674638256168252850316)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928)) (.fork (leaf 1204243) (leaf 12645793161219))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 83023128322179) (leaf 85222151577731)))) (.fork (.fork (.fork (leaf 116008477155459) (leaf 85222285795459)) (.fork (leaf 116008611373187) (leaf 116008879808643))) (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 15944596496403) (.fork (leaf 46731190509587) (leaf 15944596496389)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 46731190509573)) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117110136316053) (leaf 117110136283269)))) (.fork (.fork (.fork (leaf 7822122132367603810436) (leaf 7822230220957683957892)) (.fork (leaf 1237015) (leaf 17044108140563))) (.fork (.fork (leaf 47830836387863) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301523) (leaf 100615582834835)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))) (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 84122774184073) (leaf 119307280490633))))) (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392))) (.fork (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200)) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (.fork (leaf 32437673631771) (leaf 50029859676187)) (.fork (leaf 32437539397651) (leaf 50031738724379))) (.fork (.fork (leaf 32437673615379) (leaf 50031738740763)) (.fork (leaf 102815008776339) (.fork (leaf 120407194820755) (leaf 120409073901723)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6862900449933387776138) (leaf 8043492070650799079562)) (.fork (leaf 8043618172539944263818) (leaf 8043618171440365453450))) (.fork (.fork (leaf 18143888236557) (leaf 15944730714125)) (.fork (leaf 51129237069845) (leaf 85835946946058649289785356)))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (leaf 85837127663781805736280076)) (.fork (leaf 85837127663780156267462668) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 1302559) (leaf 52228882915351)) (.fork (leaf 86440483642843358226989070) (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)))))) (.fork (.fork (.fork (.fork (leaf 88521357615255) (leaf 105014166282395)) (.fork (leaf 122608365609119) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191075032088930599054)))) (.fork (.fork (.fork (leaf 8191210140627843104918) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022470681)) (.fork (leaf 18144022470673) (.fork (leaf 35736342749213) (leaf 18144022437905)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 18143888220177) (leaf 35736342732825))) (.fork (.fork (leaf 53328528777241) (leaf 35736342732817)) (.fork (leaf 35736342700049) (leaf 53330676293657)))) (.fork (.fork (.fork (leaf 88521357598865) (leaf 123705863954585)) (.fork (leaf 123705863954577) (leaf 123705863905425))) (.fork (.fork (leaf 7084274890716363292816) (leaf 1335331)) (.fork (leaf 23641983311875) (leaf 91820295217283))))) (.fork (.fork (.fork (.fork (leaf 94019318472835) (leaf 124805644050563)) (.fork (leaf 94019452690563) (leaf 98417499201667))) (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (.fork (leaf 55528088969251) (leaf 55528357404707)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 55528088969221) (leaf 55528357404677)) (.fork (leaf 95119098552483) (.fork (leaf 99517145063587) (leaf 125905424130211)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 99517413499043) (leaf 125905692565667)) (.fork (leaf 125906229436579) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125906229436549))) (.fork (.fork (leaf 8412490009117514285188) (leaf 1368103)) (.fork (leaf 25841275035683) (.fork (leaf 88859811120685952352403462) (leaf 96218610196643)))))) (.fork (.fork (.fork (.fork (leaf 100616656707747) (leaf 127004935774371)) (.fork (leaf 100617059377319) (leaf 127005875314855))) (.fork (.fork (leaf 100617059360931) (leaf 127005875298467)) (.fork (leaf 127005875364007) (leaf 8486285992611741450374)))) (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 97318121824421) (.fork (leaf 101716168335525) (leaf 92919941079177)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128104447402121)) (.fork (leaf 97318121808009) (leaf 101716168319113))) (.fork (.fork (leaf 6789194545579406164104) (leaf 8560118009301034123428)) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208)))) (.fork (.fork (.fork (leaf 8560118009301034123400) (leaf 8560118009301034107016)) (.fork (leaf 1400875) (leaf 32438747504683))) (.fork (.fork (leaf 58827026571307) (leaf 32438613270563)) (.fork (leaf 58827831877675) (leaf 32438747488291))))) (.fork (.fork (.fork (.fork (leaf 58827831894059) (leaf 90068884478223274941366282)) (.fork (leaf 96218878664867) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (leaf 129205167055019)))) (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 8633913991695816810634) (leaf 8633913990596238000266))) (.fork (.fork (leaf 8633913991695749628042) (leaf 1417261)) (.fork (leaf 59926672416811) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (.fork (leaf 130303739125925) (leaf 130304812884139)) (.fork (leaf 130303739125901) (leaf 130304007577765)))) (.fork (.fork (.fork (leaf 130304812916909) (leaf 103915460010125)) (.fork (leaf 130304812884133) (leaf 130303739076749))) (.fork (.fork (leaf 130304812884109) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)))))) (.fork (.fork (.fork (.fork (leaf 8707709974640019669132) (leaf 8707709976289488437388)) (.fork (leaf 1433647) (leaf 26941189349391))) (.fork (.fork (leaf 61026184060971) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 97318524510375) (leaf 131403519221931)) (.fork (leaf 131403519221903) (leaf 131403384971431))) (.fork (.fork (leaf 131404458746027) (leaf 105015105872015)) (.fork (leaf 131404458746023) (.fork (leaf 131403384938639) (leaf 131404458745999)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 7010555477762724118670) (leaf 8781442908838841073806)) (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958))) (.fork (.fork (leaf 8781505959233624260750) (leaf 1450033)) (.fork (leaf 26941189365801) (leaf 35737416622125)))) (.fork (.fork (.fork (leaf 26941189365777) (leaf 35737416622121)) (.fork (leaf 26941189333009) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605737) (leaf 26941055115281)) (.fork (leaf 35737416605713) (leaf 35737416572945))))) (.fork (.fork (.fork (.fork (leaf 97318524526761) (leaf 97318524526737)) (.fork (leaf 132503030849709) (leaf 97318524493969))) (.fork (.fork (leaf 132503030849705) (leaf 132503030849681)) (.fork (leaf 97318390276241) (leaf 132503030833321)))) (.fork (.fork (.fork (leaf 132503030833297) (leaf 132503030800529)) (.fork (leaf 8855301943827497320616) (leaf 8855301943827497320592))) (.fork (.fork (leaf 1466419) (leaf 63225878437923)) (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 103916265447589)))) (.fork (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 134702859460773))) (.fork (.fork (leaf 134702859460757) (leaf 6936804533563976614036)) (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)))))) (.fork (.fork (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 105015777091751))) (.fork (.fork (leaf 101717107859607) (leaf 105015642841255)) (.fork (leaf 135802505322663) (leaf 135801968320663)))) (.fork (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (.fork (leaf 35737953443865) (leaf 101717107974313)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101717107974297) (leaf 136901614297269)) (.fork (leaf 101717107875993) (leaf 136901614297257))) (.fork (.fork (leaf 136901614297241) (leaf 101716973658265)) (.fork (leaf 136901614280873) (leaf 136901614280857)))) (.fork (.fork (.fork (leaf 136901614182553) (leaf 1531963)) (.fork (leaf 94902964506261946789871642) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 94905178124558541550600218)) (.fork (leaf 105016045559979) (leaf 138001528627387))))) (.fork (.fork (.fork (.fork (leaf 103916399583387) (leaf 7010609527555859234970)) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)) (.fork (leaf 9224227823600260169882) (leaf 1548349)))) (.fork (.fork (.fork (leaf 35738222026797) (leaf 35738222026781)) (.fork (leaf 68723839311931) (leaf 33539064438813))) (.fork (.fork (leaf 68723570860077) (leaf 68723570860061)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68723570745373) (leaf 103916399665325)) (.fork (leaf 139100906021045) (leaf 139100906021037))) (.fork (.fork (leaf 139100905971885) (leaf 9298023808194401697948)) (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356244527)) (.fork (leaf 35738356244511) (leaf 69823350956091))) (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 34638576082975)))))) (.fork (.fork (.fork (.fork (leaf 69823216705583) (leaf 69823216705567)) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527)))) (.fork (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 140200551768223))) (.fork (.fork (leaf 9371810785588751483038) (leaf 35737953509409)) (.fork (leaf 70922862534705) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228420168508112928) (leaf 1613893))) (.fork (.fork (leaf 55531042086981) (leaf 55530505150469)) (.fork (leaf 55531042021381) (leaf 125907840344261)))) (.fork (.fork (.fork (leaf 125908377215173) (leaf 117111478853765)) (.fork (leaf 125907571875973) (leaf 125908377247941))) (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))))) (.fork (.fork (.fork (.fork (leaf 198) (leaf 6912925767)) (.fork (leaf 807167736395659413314345648134) (leaf 13893181639))) (.fork (.fork (leaf 14430052551) (leaf 15503794375)) (.fork (leaf 13490512007) (leaf 14430101703)))) (.fork (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 44535120453641) (.fork (leaf 57730333745223) (leaf 48933166964745)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))) (.fork (.fork (leaf 110514274869385) (leaf 114912455614601)) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (.fork (leaf 128106595147913) (leaf 8560262142083443753096)) (.fork (leaf 74) (leaf 202))) (.fork (.fork (leaf 817072465783336024931681452042) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772377291)))))) (.fork (.fork (.fork (.fork (leaf 14698504331) (leaf 15772246155)) (.fork (leaf 70730204155725631133859978) (leaf 44535388921869))) (.fork (.fork (leaf 42336231399437) (leaf 59929625469003)) (.fork (leaf 51132458688525) (leaf 59928551710733)))) (.fork (.fork (.fork (leaf 114912724082885) (leaf 130306155323595)) (.fork (leaf 114912724082829) (leaf 121509793849541))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 44535523139655)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232104534087) (leaf 61028197556295)) (.fork (leaf 43435743043599) (leaf 101553901350691461298487368))) (.fork (.fork (leaf 123709085556937) (leaf 132506252353741)) (.fork (leaf 123709085556881) (leaf 132506252353737)))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 132505178546321)) (.fork (leaf 132506252353681) (leaf 1728595))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (leaf 133605361361107))))) (.fork (.fork (.fork (.fork (leaf 133604958691475) (leaf 133605361377491)) (.fork (leaf 133605092909203) (leaf 133605361344659))) (.fork (.fork (leaf 8043744303020015894674) (leaf 1744981)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)) (.fork (leaf 117112149942421) (leaf 119311307415701))) (.fork (.fork (leaf 121510330671253) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9003002017000365523092) (leaf 9003002018649834291348)) (.fork (leaf 1761367) (leaf 52232775721031))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (.fork (leaf 119311441649815) (leaf 118211661586583)) (.fork (leaf 122609976533143) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 53332287332377)) (.fork (leaf 103972048137830297584173128) (.fork (leaf 123709622509781) (leaf 136903762043093)))))) (.fork (.fork (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 9150562459341049888920) (.fork (leaf 52233044189259) (leaf 51133398212635)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 52232909840411) (leaf 104576584825608357357961242)) (.fork (leaf 122610379350219) (leaf 121510733439179))) (.fork (.fork (leaf 121510733373595) (leaf 122610245001371)) (.fork (leaf 120410684874907) (leaf 9224371956933029675162)))) (.fork (.fork (.fork (leaf 1810525) (leaf 51133398294557)) (.fork (leaf 68725718605853) (leaf 53332555767837))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556701)) (.fork (leaf 68725718491165) (leaf 123709890978005))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 139103322218701) (leaf 9298154428528259072156))) (.fork (.fork (leaf 1826911) (leaf 69825498701855)) (.fork (leaf 69825364451415) (leaf 52232909938719)))) (.fork (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 105784551419033653416149022) (leaf 123710025195679))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862815) (.fork (leaf 140202699612319) (leaf 1843297)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490649)) (.fork (leaf 141302345490593) (leaf 123709890961617))) (.fork (.fork (leaf 141302345474265) (leaf 141302345474257)) (.fork (leaf 141302345474209) (leaf 141302345441489)))) (.fork (.fork (.fork (leaf 141302345441441) (leaf 8302034753247350751392)) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606166782115) (.fork (leaf 133606435217571) (leaf 8634112179769926238370)))))) (.fork (.fork (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598678058756990325784612) (leaf 107598678076771388835266596))) (.fork (.fork (leaf 128108474425541) (leaf 130307497681061)) (.fork (leaf 125909316706469) (leaf 128108474179749)))) (.fork (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))) (.fork (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)) (.fork (leaf 61029942616135) (.fork (leaf 61029808136231) (leaf 131407277777095)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 135805324288199) (leaf 128108608413863)) (.fork (leaf 131407143526599) (leaf 127008828350631))) (.fork (.fork (leaf 135805726941383) (leaf 131407143297191)) (.fork (leaf 135805189808295) (leaf 9076870068535266394278)))) (.fork (.fork (.fork (leaf 1908841) (leaf 57731273498665)) (.fork (leaf 57731139051561) (leaf 108807751488355205487591464))) (.fork (.fork (leaf 132506789404901) (leaf 136904835916005)) (.fork (leaf 128108608659625) (leaf 132506789404841))))) (.fork (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (leaf 136905372803273)))) (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 136904835670185) (leaf 9150666052579048063144))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150666052578913616040)) (.fork (leaf 1925227) (.fork (leaf 61030211084363) (leaf 59930564976683)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61030076604459) (leaf 109412288176133265261609002)) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 138004750229707) (leaf 131407411765419)))) (.fork (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68726792429645) (leaf 68726792429613)))))) (.fork (.fork (.fork (.fork (leaf 59930162339885) (leaf 68726792233005)) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 139104127639781)) (.fork (leaf 130307900350637) (leaf 132507057823949)))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (.fork (leaf 9298240007368016167116) (leaf 9298240007368016167084)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9298240007367613317292) (leaf 1957999)) (.fork (leaf 69826438324271) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735727) (leaf 9372026984762366017742)) (.fork (leaf 8855513644349823500462) (leaf 9372026984762365821102))) (.fork (.fork (leaf 9372026984762097385646) (leaf 9372022478413690945710)) (.fork (leaf 141303419363565) (leaf 141303419363561))))) (.fork (.fork (.fork (.fork (leaf 141303419363537) (leaf 141303419363505)) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (.fork (leaf 141303419347121) (leaf 141303419314385)) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (.fork (leaf 242) (leaf 7986913395)) (.fork (leaf 8255348851) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (.fork (leaf 7986896979) (leaf 7986896947)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8255332451) (leaf 8255332435)) (.fork (leaf 8255332403) (leaf 7718330419))) (.fork (.fork (leaf 7718199347) (leaf 16577896691)) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (.fork (leaf 16846315731) (leaf 16846315699)))))) (.fork (.fork (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (leaf 75566940623010503428030642))) (.fork (.fork (leaf 2007157) (leaf 68727329415269)) (.fork (leaf 68727329415253) (leaf 64329148571733)))) (.fork (.fork (.fork (leaf 136905641320677) (leaf 136905641320661)) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576181) (leaf 134706483732693)) (.fork (leaf 134706483732661) (.fork (leaf 134706483601589) (leaf 9298276040562678857908)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 69826975260727))) (.fork (.fork (leaf 140204444672243) (leaf 136905775538407)) (.fork (leaf 136905775538391) (leaf 136905775538359)))) (.fork (.fork (.fork (leaf 140204310421735) (leaf 140204310421719)) (.fork (leaf 140204310421687) (leaf 135805995376823))) (.fork (.fork (leaf 135805995245751) (leaf 141303956300009)) (.fork (leaf 141303956185305) (leaf 141303956185273))))) (.fork (.fork (.fork (.fork (leaf 9187586568371679461560) (leaf 2056315)) (.fork (leaf 69827377979507) (leaf 68727732068443))) (.fork (.fork (leaf 68727732068411) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187)))) (.fork (.fork (.fork (leaf 67627683504187) (leaf 67627683373115)) (.fork (leaf 139105067229419) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (.fork (leaf 138005018665147) (leaf 138005018534075)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9372081034554964132026) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700))) (.fork (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276)) (.fork (leaf 114852675792886373586534460) (leaf 141304224653501)))) (.fork (.fork (.fork (leaf 9335178535360133824700) (leaf 2089087)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))) (.fork (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430)) (.fork (leaf 115457101795695841518534718) (.fork (leaf 141304358985967) (leaf 141304358985919)))))) (.fork (.fork (.fork (.fork (leaf 141304358953199) (leaf 141304358953151)) (.fork (leaf 141304358887615) (leaf 9408965512754617893054))) (.fork (.fork (leaf 2105473) (leaf 70927023841377)) (.fork (leaf 70927023841345) (leaf 70927023611969)))) (.fork (.fork (.fork (leaf 141304359002337) (leaf 141304358969585)) (.fork (leaf 141304358969569) (leaf 141304358904033))) (.fork (.fork (leaf 141304224751841) (leaf 141304224686305)) (.fork (leaf 141303956250849) (.fork (leaf 9482770506747171700928) (leaf 3162371)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3187075) (leaf 3195139)) (.fork (leaf 3227907) (leaf 3252619))) (.fork (.fork (leaf 3260675) (leaf 3285391)) (.fork (leaf 3326211) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3416479) (leaf 3424517)) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3211529)) (.fork (leaf 3178765) (leaf 3326221))))) (.fork (.fork (.fork (.fork (leaf 3211535) (leaf 3244303)) (.fork (leaf 3326223) (leaf 3457297))) (.fork (.fork (leaf 3211543) (leaf 3227927)) (.fork (leaf 3277079) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3375389) (leaf 3391773)) (.fork (leaf 3490077) (leaf 3522845))) (.fork (.fork (leaf 3359007) (leaf 3408159)) (.fork (leaf 3211559) (.fork (leaf 3424553) (leaf 3195179)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3244331) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3359035) (leaf 3391803)))) (.fork (.fork (.fork (leaf 3506491) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))) (.fork (.fork (leaf 3408193) (leaf 3440961)) (.fork (leaf 3473729) (.fork (leaf 3506497) (leaf 3522881)))))) (.fork (.fork (.fork (.fork (leaf 3547567) (leaf 3211591)) (.fork (leaf 3227975) (leaf 3293511))) (.fork (.fork (leaf 3162443) (leaf 3195211)) (.fork (leaf 3244363) (leaf 3293515)))) (.fork (.fork (.fork (leaf 3342667) (leaf 3211601)) (.fork (leaf 3424597) (leaf 3211609))) (.fork (.fork (leaf 3227993) (leaf 3359067)) (.fork (leaf 3490139) (.fork (leaf 3211615) (leaf 3244383)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277151) (leaf 3318163)) (.fork (leaf 3342687) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3309929) (leaf 3539307)))) (.fork (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3244399) (leaf 3342703))) (.fork (.fork (leaf 3482023) (leaf 3252619)) (.fork (leaf 3449251) (leaf 3219847))))) (.fork (.fork (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3506557)) (.fork (leaf 3539325) (leaf 3359103)))) (.fork (.fork (.fork (leaf 3383707) (leaf 3408255)) (.fork (leaf 3539327) (leaf 67))) (.fork (.fork (leaf 195) (leaf 10200743943)) (.fork (leaf 10201653272) (.fork (leaf 10604306462) (leaf 11275395112)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 11543830572) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080701492))) (.fork (.fork (leaf 12483354682) (leaf 14228185172)) (.fork (leaf 15301927012) (leaf 16107044871)))) (.fork (.fork (.fork (leaf 16107233392) (leaf 16643981319)) (.fork (leaf 16644104312) (leaf 17046757502))) (.fork (.fork (leaf 9664815120) (leaf 10201686040)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12483387450)) (.fork (leaf 14228217940) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (.fork (leaf 83572547584016) (leaf 86871082516496)) (.fork (leaf 92368640737296) (leaf 95667175669776))) (.fork (.fork (leaf 125353990062096) (leaf 131951059927056)) (.fork (leaf 136349106503696) (.fork (leaf 138548129792016) (leaf 139647641436176)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 86871619387416) (leaf 92369177608216)) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (.fork (leaf 102264782405656) (leaf 116558433779736)) (.fork (leaf 125354526933016) (leaf 131951596797976)))) (.fork (.fork (.fork (leaf 136349643374616) (leaf 139648178307096)) (.fork (leaf 92369580261406) (leaf 95668115193886))) (.fork (.fork (leaf 102265185058846) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 139648580960286))))) (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (leaf 102265856147496))) (.fork (.fork (leaf 13892911144) (leaf 116559507521576)) (.fork (leaf 125355600674856) (leaf 131952670539816)))) (.fork (.fork (.fork (leaf 136350717116456) (leaf 139649252048936)) (.fork (leaf 95669054717996) (leaf 98967589650476))) (.fork (.fork (leaf 131952938975276) (leaf 136350985551916)) (.fork (leaf 138550008840236) (.fork (leaf 102266258800686) (leaf 116559910174766)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125356003328046) (leaf 131953073193006)) (.fork (leaf 136351119769646) (leaf 138550143057966))) (.fork (.fork (leaf 139649654702126) (leaf 102266661453876)) (.fork (leaf 125356405981236) (leaf 131953475846196)))) (.fork (.fork (.fork (leaf 136351522422836) (leaf 138550545711156)) (.fork (leaf 139650057355316) (leaf 116560715481146))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 138550948364346) (.fork (leaf 139650460008506) (leaf 16107044943)))))) (.fork (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 17046683727))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 138552693194836)))) (.fork (.fork (.fork (leaf 139652204838996) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 138553766936676))) (.fork (.fork (leaf 136355548954736) (leaf 138554572243056)) (.fork (leaf 139654083887216) (.fork (leaf 138555109113976) (leaf 139654620758136)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 0 1 [1, 2] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩,⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩,⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩,⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 5] (by decide)),(m.upC 1 0 [0, 3, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 17] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 17] (by decide)),(m.upC 1 0 [0, 5, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.upC 2 0 [3, 0, 34] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩,⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩,⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩,⟨(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 19] (by decide)),(m.upC 3 1 [1, 7, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 1, 13] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩,⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [1, 21, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)),(m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 21] (by decide)),(m.upC 5 1 [7, 1, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)),(m.upC 5 1 [1, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),(m.sepC 6 (by decide))⟩,⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)),(m.upC 7 1 [6, 3, 15] (by decide))⟩,⟨(m.upC 7 1 [6, 3, 23] (by decide)),(m.upC 7 1 [6, 3, 39] (by decide))⟩⟩,⟨⟨(m.upC 7 1 [5, 3, 15] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.sepC 8 (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 10, 0] (by decide)),(m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩,⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩,⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 13] (by decide)),⟨(m.upC 9 0 [8, 13, 41] (by decide)),(m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)),(m.upC 9 0 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)),(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 8, 14] (by decide))⟩⟩,⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 9, 3] (by decide)),(m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [13, 14, 28] (by decide)),(m.upC 12 0 [13, 14, 44] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),(m.upC 12 0 [14, 28, 44] (by decide))⟩,⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28] (by decide)),(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 4, 28, 44] (by decide)),(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))⟩⟩,⟨⟨(m.upC 13 0 [12, 15, 5] (by decide)),(m.upC 13 0 [12, 9, 5] (by decide))⟩,⟨(m.upC 13 0 [12, 9, 45] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))⟩,⟨(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩,⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [12, 10, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 12, 30] (by decide))⟩,⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 13, 11] (by decide))⟩,⟨(m.upC 15 0 [14, 13, 7] (by decide)),⟨(m.upC 15 0 [14, 13, 31] (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 47] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [11, 7, 31] (by decide)),(m.upC 15 0 [11, 31, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨⟨(m.lowC 15 1 [14, 13, 11, 7, 31] (by decide)),(m.sepC 16 (by decide))⟩,⟨(m.upC 16 0 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [17, 0, 48] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 24, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)),(m.upC 16 1 [20, 0, 48] (by decide))⟩,⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [16, 19, 49] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 1] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)),(m.upC 17 0 [21, 1, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 21] (by decide)),⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),(m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩,⟨(m.upC 18 0 [19, 16, 22] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 16, 22] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 18 1 [19, 16, 26] (by decide)),(m.upC 18 1 [19, 16, 50] (by decide))⟩,⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 19 (by decide)),(m.upC 19 0 [18, 17, 3] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 23] (by decide)),⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [17, 23, 3] (by decide)),(m.upC 19 1 [17, 27, 3] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩,⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 0 [21, 28, 52] (by decide)),(m.upC 20 0 [22, 16, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 0 [22, 28, 52] (by decide)),(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.upC 20 1 [21, 22, 16] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.lowC 20 1 [21, 22, 28, 4, 52] (by decide)),(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 53] (by decide)),⟨(m.upC 21 0 [20, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [20, 17, 53] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 5, 53] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),(m.upC 21 1 [17, 29, 5] (by decide))⟩,⟨(m.upC 21 1 [17, 29, 53] (by decide)),(m.upC 21 1 [17, 5, 53] (by decide))⟩⟩,⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)),(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.sepC 22 (by decide)),(m.upC 22 0 [23, 20, 6] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 6, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 30, 54] (by decide)),(m.upC 22 1 [18, 30, 6] (by decide))⟩,⟨(m.upC 22 1 [18, 30, 54] (by decide)),⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.upC 22 1 [30, 6, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),(m.sepC 23 (by decide))⟩,⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 19, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩,⟨(m.upC 23 1 [22, 21, 55] (by decide)),(m.upC 23 1 [22, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 19, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [21, 7, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩,⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))⟩⟩,⟨⟨(m.sepC 24 (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.upC 25 1 [29, 17, 57] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 18] (by decide))⟩⟩,⟨⟨(m.upC 26 1 [27, 18, 10] (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩,⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [31, 19, 11] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩,⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.upC 28 1 [29, 30, 20] (by decide)),(m.upC 28 1 [29, 30, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 13] (by decide))⟩,⟨(m.upC 29 0 [28, 31, 61] (by decide)),(m.upC 29 0 [28, 21, 13] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [28, 13, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [31, 21, 61] (by decide)),(m.upC 29 0 [31, 13, 61] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 29 0 [21, 13, 61] (by decide)),(m.upC 29 1 [28, 25, 21] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 61] (by decide)),(m.upC 29 1 [28, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩,⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩,⟨(m.upC 30 0 [31, 28, 14] (by decide)),(m.upC 30 0 [31, 28, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩⟩,⟨⟨(m.lowC 30 1 [31, 28, 22, 14, 62] (by decide)),(m.upC 31 0 [27, 23, 15] (by decide))⟩,⟨(m.upC 31 0 [27, 23, 63] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩,⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [37, 49, 1] (by decide))⟩,⟨(m.upC 33 0 [41, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 49] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 41, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 49, 1] (by decide)),(m.upC 33 1 [37, 41, 49] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩,⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 34 1 [35, 38] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨⟨(m.sepC 35 (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 43, 3] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩,⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 0 [36, 53, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 5] (by decide)),(m.upC 37 1 [36, 33, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),(m.upC 38 0 [36, 34, 54] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [35, 47, 7] (by decide)),(m.upC 39 1 [35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.sepC 40 (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),(m.upC 40 1 [42, 44, 56] (by decide))⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),(m.sepC 41 (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.upC 41 1 [40, 33, 9] (by decide)),(m.upC 41 1 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩,⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)),⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 0 [45, 36, 12] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 61, 13] (by decide))⟩,⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩,⟨⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [44, 42, 62] (by decide)),(m.upC 46 0 [44, 42, 14] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)),(m.upC 47 1 [46, 43, 63] (by decide))⟩,⟨(m.upC 47 1 [46, 63, 15] (by decide)),(m.upC 47 1 [45, 43, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),(m.upC 47 1 [45, 39, 63] (by decide))⟩,⟨(m.upC 47 1 [45, 63, 15] (by decide)),(m.upC 47 1 [43, 39, 63] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 56, 16] (by decide)),⟨(m.upC 48 1 [52, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 33, 17] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),(m.upC 50 1 [51, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [48, 34, 18] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [58, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩⟩⟩,⟨⟨⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 19] (by decide))⟩,⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [49, 35, 19] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))⟩,⟨(m.sepC 52 (by decide)),⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 60, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩,⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 50, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 63] (by decide)),(m.upC 55 1 [54, 51, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 55 1 [54, 63, 39] (by decide)),(m.upC 55 1 [54, 63, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 51, 39] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 63, 23] (by decide)),(m.upC 55 1 [51, 63, 39] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩,⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩,⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))⟩⟩,⟨⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 25] (by decide)),⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 58 (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 0 [56, 62, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.upC 59 1 [58, 63, 51] (by decide))⟩,⟨(m.upC 59 1 [63, 51, 43] (by decide)),(m.upC 59 1 [63, 51, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 28] (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 60 0 [56, 52, 28] (by decide)),(m.upC 60 0 [56, 44, 28] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 52, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.upC 61 1 [63, 53, 29] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [60, 58, 54, 46, 30] (by decide)),⟨(m.upC 62 1 [63, 60, 54] (by decide)),(m.upC 62 1 [63, 60, 30] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 62 1 [63, 58, 54] (by decide)),(m.upC 62 1 [63, 58, 30] (by decide))⟩,⟨(m.upC 62 1 [63, 54, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.sepC 63 (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [62, 61, 47] (by decide)),(m.upC 63 1 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 1 [62, 59, 47] (by decide)),(m.upC 63 1 [62, 55, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [61, 59, 47] (by decide)),(m.upC 63 1 [61, 55, 47] (by decide))⟩,⟨(m.upC 63 1 [59, 55, 47] (by decide)),⟨(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩,⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩,⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 7 (by decide)),(m.bitC 1 2 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 3 1 (by decide))⟩,⟨(m.bitC 5 0 (by decide)),(m.bitC 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 6 1 (by decide)),(m.bitC 6 2 (by decide))⟩,⟨(m.bitC 6 5 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨⟨(m.bitC 10 1 (by decide)),(m.bitC 10 2 (by decide))⟩,⟨(m.bitC 10 3 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 13 0 (by decide)),(m.bitC 13 1 (by decide))⟩,⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 1 (by decide))⟩,⟨(m.bitC 18 1 (by decide)),⟨(m.bitC 19 2 (by decide)),(m.bitC 20 1 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 20 2 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 28 0 (by decide)),(m.bitC 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 28 4 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩,⟨⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩,⟨(m.bitC 31 3 (by decide)),⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 34 1 (by decide))⟩,⟨(m.bitC 34 2 (by decide)),(m.bitC 34 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 0 (by decide)),(m.bitC 36 1 (by decide))⟩,⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 41 2 (by decide)),(m.bitC 43 1 (by decide))⟩⟩,⟨⟨(m.bitC 43 2 (by decide)),(m.bitC 44 0 (by decide))⟩,⟨(m.bitC 44 4 (by decide)),⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 51 4 (by decide)),(m.bitC 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 2 (by decide)),(m.bitC 54 5 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩,⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩,⟨(m.bitC 62 5 (by decide)),(m.unitC 32 0 (by decide))⟩⟩,⟨⟨(m.unitC 32 1 (by decide)),(m.pairC 2 0 11 0 (by decide))⟩,⟨(m.pairC 2 1 11 0 (by decide)),⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 1 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 28 0 (by decide)),(m.pairC 2 1 41 0 (by decide))⟩,⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩,⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 7 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 1 19 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 1 28 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),(m.pairC 4 1 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩,⟨(m.pairC 7 0 19 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 49 0 (by decide)),(m.pairC 7 0 55 0 (by decide))⟩,⟨(m.pairC 7 0 59 0 (by decide)),⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩,⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 28 0 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩,⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 25 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 38 1 (by decide)),(m.pairC 19 0 41 0 (by decide))⟩,⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 62 0 (by decide))⟩,⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 21 0 55 0 (by decide)),(m.pairC 21 0 59 0 (by decide))⟩,⟨(m.pairC 21 0 61 0 (by decide)),⟨(m.pairC 22 0 28 0 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩,⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 25 0 28 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),(m.pairC 25 0 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 59 0 (by decide)),(m.pairC 25 0 61 0 (by decide))⟩,⟨(m.pairC 25 0 62 0 (by decide)),(m.pairC 28 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 61 0 (by decide)),⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 59 0 (by decide)),(m.pairC 55 0 61 0 (by decide))⟩,⟨(m.pairC 55 0 62 0 (by decide)),⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,28589718409226,46181904453643,81366276542476,46182978195469,81367350284302,151736094461967,81369497767952,310099059052561,327691245096978,362875617185811,433244361363476,327692318838805,362876690927638,362878838411287,433247582588952,433251877556249,50583172648988,59379265671197,59379802542110,332092513292319,340888606314528,464033908625441,340889143185442,464034445496355,464035519238180,94567933251621,367281180872742,376077273894951,499222576205864,376077810765865,393669996810282,499223113076779,499224186818604,27651706925,55572729903,57720213552,62015180849,53959954482,57720410163,62015377460,62015639605,62013018166,230917039886392,178140479787065,230921334984762,195732665831483,230917037920316,459649822396477,477242008440894,512426380529727,442056560644160,459649820430401,512430675628098,477242006474819,512426378563652,398961164933269543421546566,58794086471,63089053768,55033827401,63089512522,63086891083,34536232497912903700557,178141553659982,169343313154127,239718501879888,204529832726609,239714204815442,459650896138323,521224621297748,459650894303317,486039175204950,521223547293783,450852653797464,521227842523225,521223545458778,21745864796,25503961182,29798928480,21206896738,32174977212080062009443,208931102888036,208930563919973,477245766996070,490440443531367,543217001664616,477245765029993,472846644777066,490439904563307,208932176760940,204533591281773,208931637792878,490441517404271,486042933760112,486042931925105,490440978436210,481642737930355,34536448719079703908468,244119770468469,244119231500406,525629111111799,543221297156216,512434432610425,525628574109818,508035312357499,543222907768956,525628572143741,543220758188158,244120844341375,239722258862208,244120305373313,525630184984706,552018464051331,521231599505540,525629647851653,552019000922246,525629646016647,516831405510792,552017925083273,31947657354,33021399179,31409672332,31408623757,33021464718,31947067535,31946543248,31945494673,33020809362,33020285075,33019236500,26576785557,22281818262,66311590039,67385331864,65774129305,65773605018,65772556443,67385397404,66311000221,66310475934,66309427359,67384742048,67384217761,67383169186,60941766819,60940718244,56645750949,302267762492004626020765862,274909317206183,274909316681896,257312835670185,547622564827306,547622564303019,547622563254444,556418657849517,556418656276654,538822176313519,538822175264944,538817880297649,279307900653746,279307900129459,279307899080884,560817778692277,547623101763766,547623101239479,547623100190904,560817240772794,560817239724219,543220758712508,543216463745213,279309511921854,274910927491263,274910926442688,279308974526657,279308974002370,279308972953795,270508584964292,270504289996997,556420268658886,556420267086023,560818315169992,560818314645705,560818313597130,552017925607627,552013630640332,379611858025047785011482830,35421892403824187412689,2416744297419774144179768430802,295012731564574974149791956,2525699939344351588941450088662,25962752021863400147132925538177239,27451673835331179581659,295005647204103767823323358,251482546378130106297258208,311907879299243541086212322,23909610725211147210979,2416152805,4026765543,6174249192,10469216489,36780085483,38390698221,40538181871,44833149169,3490025715,4026896629,11543089399,37853958393,38390829307,41612054781,45907022079,129756063437056,129756062912769,402469848453378,411265941475587,398071264547076,398071264022789,411266478346502,402469311058183,402469310533896,411265404080393,411265403556106,31289353326164871090443,33650536567599693697292,394124871286943072905269517,33945864629959086248206,200133935993103,186939257491728,472847183614225,481643276636434,468448598135059,481643813507348,472846644646165,481642737668374,235322603573527,508035851194648,516831944216857,503637265715482,508035312226587,516831405248796,2525699939344351588937154498845,2357267556681259372349974155550,110874169631,86178107680,26714110299565811962146,37635807919851809476900,379619974628471217820340518,379620269776376397173166376,257527913381994995692802346,2079965361398734984301899256108,276870726549865660946780462,111947911472,110876397873,20203726429766389912307142815322423,295012141304800008190693688,114094936377,461828554846805744978694459,461828554846755158853521725,2476177510334555939557612818750,494455678061052546466844992,2297839181240535331792960917825,295012731600610359648588099,273243506387217992029409604,2060145022143449308805405741381,2476152119350389026202514690374,2476152119350389026210031046983,2139382855178826834701491671368,2476177510334592010144664064329,116241895754,116243075403,301056917940763964056211789,2060145021258005580073207730510,291385511383846930658562384,36750364204313750999378,461828554846805749273661780,295010370147117758516138326,278084965896596592349352280,2228553225847193157073919119706,33650536567599694778715,31288614639056880046429,3268312835528038054057002471775,102284235105,2436495720376259463441191375202,297423793991242605182685539,28042366043830084112741,229723062631056051436032358,301057360662582140735721834,102284431723,3773395991840173693419877044588,696981374102783336584288512231770890441069,15416443854579744614076152982016366,110337495407,3119763651097492908273139454320,696979375635865440794415236090395668844913,478750269027835068952154482,484784271504135513069195636,3819501137640591734,2317700629729882809175822897527,295004909280271238586569082,301050571450086497807700347,308304126367774272855937404,2525627403204806843238224007549,2198811231504886504404969623934,113022505343,27747218134252147839361,24501764877506079494713451443851650,470287788290532664729211268,470277161668759962972721542,3119739471842978618173023195529,3773371812585659403319760785803,83086648552810605844948581005076337038,27009186215327559356815,301056475002715806500065684,25475914766627096899847914416869781,111950074262,2139382855178826834700954407321,37634727005355653271962,301050276302176920407773595,284125610047548079492993437,2357267556681259363553881133470,1881880445346907620353327534495,2515715411848028972333639930275,2079960525695456527984223687076,2466266734841771506305476989352,302259054529800367040696745,1733320387077744279796490441131,34536232493505190302125,2466248593722380715915632447918,3169281252668854067275066937775,2436495720376259463441191571888,2466273982050450724810612576689,36749283289814641971636,302259202175839138057359798,308303240906033336071000503,37634654943360616010169,295011697718145550341771706,696981374102783336584288512231770889916860,36602664210315653419454,23204007592449161808782309384982976,25475914766626949163754738743677378,3109780340941191454815375233475,308312391481982579375968708,301058836456188620449812934,3773395991840173693417729036743,70456386216624323759461067773664432587,111946928588,2436495720376259463445487063501,297423351269384840449135055,461828554846790351815905745,30830520495764186554687255288386004,479948568225676996370371030,301058541254246842370396633,4288379048182891887777912721882,70452816175774495827795735522111001053,297423793991242607867564511,479958604479581744309408225,70457359891139638563532955323616924132,110873776613,25475914766627096899847914417197542,696982703574227489305465605738508566008295,308312981777792938081489384,302259497341767518455140841,22716853402797709424417319644860907,2416735828444972180940004954604,295005647204108173386584557,115168154094,3119720129029576518541408604656,2545513032866859723422497837554,2436488466673677722497690833395,195868859424670205243167220,227305210955793596409876981,303466651661380148934578678,27585315141253940271372237661835768,23203690661661232960485980597948921,276871759909884336914338299,27747218134252143677948,276870283918123871910334973,30830530399284500837703066202313214,116242878975]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 83337920030928114182158989758714409997170689413927075128402007707187774758916756293733242828879582524497354575504785506644685452100535937349270875092239881812090078546118282807829189005796161382538746882688248098293889067790462289046506070385685408271228143336135936527676226530177740408544241735134179450804474165646490752448971972988596378927895714341310049748108252072917263839981680711048529521732316776566638055485758040948814297794166948847899664020492139880780415051505747177723319519865205336105045491238662832131185768205541205682616038778297630870438185697670141378877908971105052177630990859947925044747474158094938324154697363262504946617557747705124031470808063803421143272367806830984549915353841086277665535699120196885732812928215521430835109423616974500241464164149090603941600669271535545348446762983993887591484478378829619563331461240864139907254016479859320163752329907120828385405505393163175650437301840408828286114367300136404229595571786170397569569628959646245908095299200100629869980212040130019017963039365080519659511396817178762681794164332006584651662496345103379447655885264748671211780679257613530049433788334013182448035898157449280163273471672817130824528382214509413811552719949746299287167248591311456005092310726453715292937527750095663996331258250088517094231727181238438355998155578322575330031769722784850967830089141911157338504462011698177233207136750066740299322019047443562390040748038361713434813740679483336911521971646554915803103568890339014341744755791348986791637546691509003300802060577640000008132944179216933236507518831824438624885983041012956129737992646673135249327995769567569703416156737991977767112664493977967867331637597855892637551932604355095149778282934933739975046258917920030418615201495231140528920080387217192759417757766098484302550989753550015783850509275190556546164755261816432746817472214159508642607471449649007964308187914712162604814086630239233894076351703568649136490523150875552018951035099461081380337647004654556177913066646787199580235791963357216692225521475625277285799380126576717360703509871291221829974168860490600811798947587339030432126598065949056497653853253033071314114522945829312552475686501446681391978071814932545941929158978166231990234712880255573260533408187178081394986925941662872895865269130922945631129099587420028223422324642710532408268199048715580872511176570342170451335731336187492571310069788549977359592465131271487829667350778552077194090796421911510188249079984246733327079080986140895182753482868339690274792170371917456379887097906348080679881209049835759457641644531442288090099887491713182299351551380997426346847674194894841093444719475652900413297377664444358531940894177615600261312883792477275519340633566286852886150484663751188883581028086143017621529767447337257539902154543154284308626048674598561558942795938131384712649403522798763618664336631044880363667239144225955462044140580080707693960781984306909173766161128347151797786551066571125871899575008424693024050250882393025076593197896963673952323638716086208990966499142788099298759553159283362684464820984630039094696446099218492019623385777454683356800950587092798292147073710910545707710365421851377179699887844374561790632690812871706061823746846746225309743448252584254578166314524368177746290347638871659103282475359827675308214495293085749782064466415782085778475194691869166488769078430210514649640784347066042881376872004551009485248167165138849058290673335643445331658166216443498561530783589883646308460537681337813904136938208485024700588372595526864617623937295535976257994760335842585211178532914031396446188974849625609396383983471946283709704419939910526039300426443345610725979168268104411524000609560358005372539520106662282860367701411076576340435438703908595909117384964714619564493894990738385282236273370964169689064814855949882527220492669350660507751767713112036913879151466036690462313661627638861742312108564039265875265759930532964902541765495369954535493707619534748047162870491411555587109747342504434972701397123601395454905092710075643423682919305620540407661454573207121734998245454333427621537107015325747800201563275105298080230210378931849003794759374905628179812015760749377947995168071974437430280473572436637702667395890206008548254270892032034564606587294586706311269233741115478832726641967968476222134143715714815994525591268455327975081986)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [25475914766626949163759140548284928,3763492480676610742045980365313,297422908529501671078990338,84566512132,102283252229,3773352469772257303686535320070,3773352469772257303688145932807,2436495720376259463445486866952,3367345621852282965716307153420,301050571432061101766021645,102821302798,696979375635865440794415236090395400507920,36749283285420354081301,20446570584895658054765477626778135,30911659965154702896478035426972187,3763492480381408725488492253724,31289353326164871647774,3109780340941191465814249509407,25962752021863695313034906650448416,3763492480381300654490599133729,3763492480381300654491941311010,25962752096817538850999688806535715,25962752096817538850997489246409252,111947452965,113021063718,36749337333016075899434,37930559510441501397552,257527470516024240295744049,305885979580639835958940210,114094019123,113020539444,110873252405,295005647186089369313841719,3793203032468739777818263032376,302259497341767517918794297,2476107384224474260752938897978,305885979634683029876970044,2268127411667032521142139195965,461828554846790343225610814,2416716485041508486718147039807,162184964378319173953034994258513367616,37339633152170875228738,696967412583903376551116235834102146798148,3109852876785534289526578057798,2436488466673677744486849548871,2416686261748444168401519415881,295005647150034184015811146,36749283289818937463373,34831632655246777520721,93912364269010545984934015816963952972636479820373,25475944477188039748974511996179030,111949288023,2466271563903663596975080739416,276877368242553078756577884,3624823851101936661010415194717,18824344290380910050531342291866208,696981374102783355927101626065837685215842,301057360662648111433388643,2436545287220325404174139560548,30830530401702795198825277953577573,3466348180898822679940456747623,2377056458551455663814051926635,3783299521305122770042350178924,70456386216624325530816945786311742064,32470161148251430589042,2228553225847625515833628430964,301057951030489675896197750,30992789678531565876407676504609399,379620269776376397172642427,25962752021863695313034906650448508,26043881735241000870702729293337220,3763492480381300689685440238281,769328260545360446222663825611524635238934569045365522,2436495720376259463439580762903,19959772940113096557003625862894361,297423793991242611088888602,302267467254038449236808478,37487134778853996598048,295011108088938300936131361,93912631899730999267345252452100039318566522589993,139587412583449966451528215391232556846357144310570,2545476756236518946122540258096,168166733312460863403999149590789296945,33649779844097590301516,35420667275173707649870,36601258895891119215440,20284846164662158320711406885868371,23909718829193849738070,166172485690399667443894345174160053081,696981373615926245292694270235690526577498,11463966099110658694938317807836153634027475845,288967363785980987213878151,93912810354696572636067743383158769081652291834764,257528946796050265823351697,23041728536384761322409794609124242,23909772878986988360595,32321614270791040504725,3783299521305050712447506158486,696981373615698460698393135481845781009318,37191986873674107360168,3464761279871864503650317151129927353791628807021992105752236091413453,37339597123373855249360,282921849910806421925336018,24339961183164980600127593654916051,2436525943521749829172438078420,696982703574187872805471228394173193688027,15416493386690639906371913330037727,4715988676523272605351967129457644492533457618637638360909299743910362216685809781012650771767054563950138367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2409914307839267915954290695877951799327689874343597181911355544294271846389485246601546931913270389410476295793753803144621383544105299500662675755715427977368221152497970046865294085333845536992954582032212118953072094101801632996223472254940246096788525819380913000489045119995376389519638218605932957767781441149601511754621584129337533219161477741840231042931096764699561584682010441024541494572410411020217006999028270201912670434878424589468002906653015400538724606696877475187929653457064820857196997887097869923931362593474771779814075663769244142120407268491623975410921620238847848760649896388156421777414966565529238478623082543862914641308816340829046679562634614182066966842016056414715480736105681857577225047901297223125593526272822830898013193534514210749636906762938001450948639215812707013923716311016005734357018823763226942739953386060823435589666758005096704084113526554843121605386942798572963054620570865268190328857759829692861288649973979660645700397561926541680234306907754232240837741376152952645934083862124722883417543699207729754051854946147316735356178558503382833007884102990314037200603202154828819636435783162488173587739991909980317674123675606826435138046570504551048198018148964395396817338532516809831625206378458338269466253233391905289620658076189642905551043459250675148483320392996500258619848534674842150049047517246073897324025461870454406011499938214839900345358545583298508985585180635255024563158543254475169223352104068381489059859397084057368473371270159116779269531600433120443834716911061083967246241074003978883173197819669086015601837563583925827506148237421657073686176417474420252626530351861626796550385456636897363967158443711040272519932064739903036129829913179762137359325440385748114415692522633999666876910143225221277829399177380420869422219199885636395302621785743471313748860752439693369209935343299883968905106168052960120218890936991786245150868472786132995299130944933551503094730913728190414953952667818899573931958445913764662204159908465948998043522559984647390486229298896724559345577377850097840648837429304526496893719172360046545238600890250828121107910592542660286639246807203533562562541170257346128931911078867955876570970458498299647098385655521089954482318320230896222316270261445022288474814462035223193402637533005591076199835377807124604416214835917805115045096711841747633528280055358576619502630446705215254180621836647763727959563022709236495093370172797164449802183101893741141156435930052989118680797824023879941452946937781529094281745212882306642893327502797407174064682963719916253855698477231083060206312578990621857579968452047854355637138173547163723214998368425047036568440592232171432212153732171583433787872804754892988277822832064752764350912098047383903980300787297076147476375308021593549815342955555705687971690896703299371349327443308939169100781960986734893224005421729624132562282473262168389923655386010170051235956510997525496863726756553175198426294784682412649160308013271363274279115960818318352817444514423683630460519012754056930241217331972067042917826953700166273172587257738937791679287141373806559261975396810392839007849775530649224505650314485064455398202793046083572040479017575564902229247905417602189588098082295954751555652299005456612274906894512703386)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2436488466673677744489534002205,34240472037204135482410,3763492480676610709047746139179,301058836672403184003355692,25962752021863695313034906650317883,459410703171527897864082510,295012731564574974148908162,20365421132186129965482570888615058,25962752021863695313052498836493459,22717170333583424789525594193958036,2228553225847085059686940284152,25962752094399687247816819125556566,170826001016408639352698665720067134821,170826406763652843000556674286314067303,170826406763652843000466490143580624232,170826406753743277466789564439808447850,170825270938805472973245823393736430955,20852783347750058860645859951383916,20852842768871944558899055109346669,20852595154266096137843747000423790,170825352009016720327063183548793492847,170826001046124037180516749860834645360,170824459503751488257478507340901127537,170826001115453515083776472983410972018,170825352009011882999660598612727436661,170826001016408639353779529630636053879,51629113449144489033320100321546535162545744142440177284847004,32174472690159777060253,30108185147923100734878,32173968282603196323231,32174472685761461818784,27451601799733551109537,34535655966782998517154,33945143970446965806499,34535439789602838222244,34535655966783267247525,34535655962384952006054,29517817271173190391207,31583672463447323907496,24795162540335207421353,29517529023204852635050,29517817253581004346795,30107896891158669956524,36750039967126250624429,36750112020318482077102,31436639013189729228207,285340291935891636538873265,360275537912893099765470642,442483380261475680100226483,336094070185619924984599988,336094070185633119124133301,319167042423477278177629622,423138205676134613663028663,1399406601705663050387139725111157526631865,308303831273901293110203834,272040779628476411782600123,253902021312832249476519356,406215605402765844656952765,324003336069786156507731390,295005647186089374683272639,297422908529495076428682688,308303240906033340366493121,279289906697023172663088578,297423793973223807016080836,3763491271455481050856539723205,3109856503562975099229216085446,493257378863210619048629703,4278468280955347790035913348552,4090301392622498481251604567498,4248757717651027156438692468172,113023030733,4169464264581917168233097631183,105504937424,475112864947218479671547346,475123491568991181428037076,106578023893,106580186582,489630601404366731524511192,109798921689,109798987226,20852634768347943637926676004345307,20852634768347943637909083818300892,20852634768347943637878297492723165,20852634768347943637944268190389726,20852634768347943637895889678767583,20852634768347943637900287725278688,20852634768347943637961860376434145,170824784022306354282237603399232591330,170824784022306355463369656071929599459,170824784022306354281697171443947148772,170824784022306354282453776181346768357,170824784022306354282345689790289679846,20852694200351194982688992741823975,20852773428513709247026586285774312,170824784022306354282201574602213561833,170824784022306354281841286632023266794,30255578934535570724331,34682797512225863112172,4863988760683451887,4863953572553266674,2545476754760869476817643771381,2545476752399434033803688416760,2545476754760617275238511023611,32470161148247404025341,423138205676125801732085246,2505892906980683546669371758079]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 793935010333337093140501686414163915021140019081592212429332484195350829831201951414914992966041437836523735936173489977835040711770049370123093957950797761753310171748144175522619378119465518323127473618244152721192322810290044153505150638093899497349163950951515559730112990822028476907981813140502185468720064666224934305138914109053277905661604094195612609592122680414525167915485610829197501258000475010201567388785242889772091214110136352137144125584457976773599328515057090856144918028849304389849850929755186111696828093241116908101084006764898268354042694707470401514934306865517030279904625788586313079103737101961359172530886715924605785125162764093735005359265192132004094027073359939701892015169799668863207690914947807998752618930684452781054774598503296402122586294306474251866142243687205175341620740461599604634780863272096368181268534657252712535838503666722839094868448962763402632507652556947244555772889916276666730277462729154242701951523031714004184677708607269638771936536823261492009357684186750640946461086955084165136042338599452013592517610998065514906037556159628916837798620103552031821445280457151423561421859657397355914846034402530073696289723293296165408849218576559368677339427474639905372568165637143053751037495635658353363503704239566438256303049705284083209186751349199269016303761741256195313881555891577802167556448236549756900474860201061147423737347685963721859729610382822021031762112994107133925950880232630866464152346662782280104797019785888363144354809011008292906182561890333312894911897564137136301587513947802761008272074698652795304204787689537287673375344122544820701957731010172410452096184751533839250950869251953079501295611960720508800788463775132749403759301194860661180566238761677716317569104744398245907630425353183621949285206321047275236113852044156082259531147970266697510970389091536785877350125984371859379315579601396454719796217679637889547675035105084723656109956887052878514663179858678916803974196271465340408513813070504751164310993989759195129281933454282698837060785994782603735120883838385740020263411502777083432197001194715235692797944996061157732496561106468758384620681493510713547221852214422174494324465716616060982147765619376408111655182092033074254278202599861735124466220544276062022657783695598028480173262917509563386539167126105358260949917967270637373910474332506870461227243117109186888435060127369054774363376409355338076281462168885496168949168516524562693440815064980401577637819001056541576810119377578294600214073440778375364931159726852649605166827168837338751504593613602184516102884414537224425617915119093981525064864575788453213071811740459723913587977967505036359706374552927723048208328045630883437398596738191233620573791388738102396820643247175697274697706109053050651284995995121704771940322907320231338055010790689847529859501008390830164152577963716600487300962309023121520431764402798503766453384016865992171368016455578305964803250361052639697262812640155118685354125468449791580396310576160572503801606505080310047157257811354434814237085081026873957503460661425604385789504571517040005301006945664091257082250934550698533748492370895927789136207139307123534580146923021499686768182675271073305793600384939242554671122733536378162260182218458248)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2505892906980683557664488035840,2416677798529620899475105158658,19797969280834683930549271726265860,1399393972254563795693032281971501666145797,290167876593017188353742342,170824053350413378387722914966929872394,2268127411667014495748241069583,24795342688717003560467,166173459780896683451945461498086233620,295012731618624756815861276,285340734711818994744170015,170824053726747150330478518536264881700,308303093296032159240263234,2060145022143449308805405611587,2436534410725430145565474788933,3819512132756706887,2416735833167861145145346496073,2416739461273719756116578145871,4576066273292424785,34240472021809630516819,170825352048630801584267473711277807189,170824784022289426811735665556609046102,20447046011897116604632826269275736,308312981777792936201655899,30831778316589461103425851427264096,25680461966938727683682,183777976401605026627982984,170825352048630801584267438526905718411,37192960029468036306583,167502525477800362327216208234809530010,27451007124446385706651,302267467019820483630143141,2347406355559875410397355841190,32174472685761461917351,1377629194593401295419422526826369738512043,664272391165903886098524722651838063974061,2416739461273719753907621893808,27156778182317086840498,1881891329073773311748234581686,2525624985795799388758018594489,11463857198781193954094022804804801377462654656,170824053330606337759156830568543819457,11463971548281233172398235485077221714888758994,308312391481982578569746134,2337456890013122228009368131344,2436525944407211570107343935251,264782796933714012697237269,308303831273901288814614294,34978161647371867461400,2238410805652363463629657446208,28383324403067220771011657282690022458073083034627726702334917509236299640,295012731564508993519982457,276871759891869935988774780,28383324403065613734788906261872285836918811571605261503746576250427053965,769332280656428047090113984424956490827815385717806991,2436488466673677744489534298000,696981374102476294813105850433238800832403,28383324403065613734788906261872318510008373338373621380973809090805274603,28383405299362468835050119335251917269181486252360570864873174868210227199]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 144232210612908533321146012655564350326591441439252855988393725942874179849988587567426661062666169985288072760105131964983979109492378422081288997139040237320750839417448833757902284293461749268950347049926491572175200553632313049912759048923225309137296393641718042675500022596714582164510777694339786156303764072659481193737378504811203115985106418027437150707255584741440389110889854492468414903645517481477788258620832144092172974309349099403249084178462107480732885368264625967204934776718340679234749471238524638764527085707269008081678190622482234360320595206552526363131862453087684205584766943721815435467599762974666639366552953137099265933125964913628228589186240117531878664803915756833529027046215983512805710245440275922862170822993645952583245082051849201750660283319519502194062518707439633403931775216600488808733824726314078779659362060297304726551152807864730054975683191885780639199138694648125266573587291074317160110827427569551244332888568545117231876821360177585342368197552725739400442655045479072546165564861040214028168310963529903223763673924538416876001168050852564260690976820164953567868231610220914397999014026605406799563888941598581577411367305033777200105195360922965018768151503358413982508802292004453041212264161229264612472102678875940930828719206591609844969759493311485763879591097028815529640905214244358099219186468506924337582012744100225794461514459032085399294695942077242934227866822035940076132600284074160385612374267463381834657155344450878125800352222776315759393379533396949097306243464878772004733276892335387542000234753348169862118511548619370732106703475181112615704327342273875622283017211112462819276810600164693715486633265818090187420636102014137119552975096930698977258217818837128652316524473848584220008775485666535876934185879415364402172102606303432528888564559136392178240713570170334448652397913357353859966710426582931611861979049495097774517083593764194738960595233804101078003109304170181102190762776568321702141581797634726290643849474222273773126407649944954394098660447897205208897995198921334276884538017422749572607207160476104792805839571524691898364370058727574700217761537622273723862731111388142187930798121035362768537062810993782788845162058803476122844272115123696886655286720048002277627000102987320997675561501393652102111512844039339004718215070863169533948021699654216957752123795909170763192616646535476906478800951383834913808742902493448355712343012187217416893941287667279653945417531942357695654214729268215338156305752927986023580694152899159152898418930603604125643881510039146094304283618618814848920615909529547798203076659674467095728700175618724390139963291317029353035539356058558224980921050283850016021773472601483950264481091685383425884195272941392366403968899025826389664960669718936203378580248778337007960124248217456260530958231412815528381766943412665315190619051479312065985540788998083937157401435432126115427787472543236125813363275400278003139349712125825386723983408562504862008046307710594111779767452767227179606541580827218900227280470924093019134047627271133686860111790029967915140242780051153620061371237540)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20852783327198320233441938642573329,411048357058066173695498270,2198811229143595156785464645664,696981374102783355927101626065837685741631,2228558066273847025726294825046,51628721100354473833235468819814999574470969104017808648214619,30845766654107052021852,3763492480676610673863373527133,31583672470044662274145,24339961177118137820708011818653796,2416730997464582686614689028197,2387020434898185801986774014057,279289906678997778231400555,36601637270827585771635,34535493832798366832756,36306615475246240864374,20852664489790252187497838551767160,3109858921414632362678089488505,2287986436843855914930518726778,170824702932290484889074863503914309757,170824459503751488258325184070846781567,295011108088942715088803968,2297837972314715717163786213505,2238416850724183394544560216195,295012731672674566862411909,2387020430027524740010343667846,2228535091959916952035344521351,2337507670653596706381431478409,1399390646101271710861543089599667829741713,36455018197933184129171,93912007413525244759664144812450087445933829134485,20852763514109372607980103150344343,27451889966313866500249,25962752096817538851017280992876699,2436495720228595419067758450844,1399393972254702428049223836753535356639391,297428959638095568348846240,2357267556533577324573147830433,1372184672503439754331684607323863545419944,286547741313379242513242287,3109856503562993133419739551924,28042438110221288937654,27156489905753658497209,227305653569584767202826427,290166991149301650295331004,290167877673984457310771391,93912631883396116427124586445391443196348940687555,20852664483745623035421079568390340,290167581445112009000786117,93912007413525244759664144819681751556982281083078,33208084954392925542600,2812787173567432501524362303690,93911739766440661320531115771684172618791051073741,259947093583189105867266255,2436561009897618968197820127441,276876482852898333780482258,290175846667452899757824212,3109856503120091105275994413269,2297896001934901068053290817750,297427631472515661773641943,301058541308287839143499996,229723062631075845329590494,170824053409834500273421168162088032479,25385746407323602491617,2436487257009826217531498338531,3892234614885201898028365322469,4143813095423580390,273244834714925284021344487,301057360770741099560048872,168167626213903181131345639724951935217,37634727000958949562611,3423140386208717045,32617194547928806299894,20040902584573217726409714872490235,20852595154266538013024786084010236,17525824341162468728607610947967235,261155133526676654541412613,222466703393909317098969351,1399406600569808488823489040211951918520584,20365421138231644363140675460995338,2387033729982806295956517427470,5709671416650001251754816520731342320740636944,32617663014660034664721,274454203490631046900324627,3763492480381408725489834432789,24339485793635942417321298967959830,24339485792427016597706669793253655,35273525729731649313048,2357317124706043034587751717145,85080895838114635599865756829499791643,2337456890013122232409830594848,577178715886279451109385750502753301633314,3109856504005751019983640271143,36749337333015270103338,696981374102783336583550101968689448753451,37930559352111826999600,170824053231562672135625161359838681394,3763492480381156539303864473907,305885979526585640750291252,2387032521352242679496432884023,297423351251352848142473528,93912587309132961585564981114558712404319160244538,93912587309132961585564981112345103115474014050619,769331915236357329618122251627032339394198926213519677,24015403015424706445376282373134654,262368634679266714182949183,36306507388855183972673,19554233678300153756698561294375237,125627218587289243271293650236764363078,297428369414349415783274824,2436557382677474330519436204361,11463857198782330135512858238931898857854343499,297423794045288006176938317,2476149696628070683185024571727,302264220284781517201021264,2228552017807249618943145875798,2228560480287842803958927628632,272040631477986096472168795,2466202654393805274084086126943,170826001046119199853114164924768590177,11463938873862037731901218591418924303050611046,301057360662648111432374631,285334093019179959473772904,2377054043947056028433671002476,2228552016921805903403476588910,256318840042486368486103407,85080490189924980418096507144166087024,11463835420706060002025831376407418477913577842,295005647204103770776639859,2387036154918913922263687666039,74445774203715786664649797383481399673,36749301299813494135163,24014927624686742370886763183380861,257528356446190115056556414,33797732162838648166787,357850307612056555664677253,272040779520321841877621127,25962752021863400147132925269547400,24015373314535170207209913720805770,34978125583382422362508,19959713518990767974763075358464397,4728307938215592944715457995365783331179534734,93912364209112208856810279164144477935302891542927,281709381649664939238496657,149555675508627120747522684244203805076,217629079942488143663765910,308312833285020260097530263,6302367049616729866070544976893973371934509620868993784219,3763492480380742148762907875740,93912854939854745313055247523392907753445240871329,243021246520722781740603811,116934137487897352642136990897105607547166095481257,308312391481989175639513514,4090301392622498481252409874859,1034583358044311657611519524814524665928108,2436525944407211570107343542701,276871759855834540557343150,37192869922289237236144,33797822254624552360370,276871759909884328860096947,37634654943364911503796,37192960029470452226486,35422018535405181606328,30698553024673011177915,20852694206395823234004044809247166,307104351286022945397316032,20852545585884473985467799903541698,3927605124642085315,20852624870873291704804134950017477,51652612997558112590278,170824053419738021621028123263678159305,31436639006588096059852,37340461887071689808333,170824053231551791065378866748884261326,37634745028553745963471,442483380261466868974721488,459410703171512495842433489,305895129976440694243203538,308303831273890294772242899,276876482798848542256011732,295004614078322860752017877,1399405271585241242906166104072727897315798,272040041236183747312163287,6302334118695614481596126564968340791814453431701263522264,459410555597559907776633305,308312390563164690628418010,259946208121428378947197405,279289021235282238562310622,308311652477198167364377057,291384329711228145885452772,301055737187024657055357413,264782796915679820830972390,1881896165367509754192568359399,3525804362961725590651708676584,2486073775323033812326495164905,1881896165367509749794790808042,2971186667866548685143282325995,2971128636475674098945734384108,11463911643958603358802281637120150572153444845,3367348035571725408464978876910,11463808181503871695567621153073529892659272177,20203657036208629072361686738442738,11463938873862037741872446130496173603452099059,2812711000024906160493820418548,1267792054142494204109090363895,8600633083084024112648552952437240,93912587232899741617230500113216282889557932251641,93911828969441393944317902842879420570305654430202,11463938871867870803722333302914524389123299835,9087618921352024811390322480585212,93912230382837022917591352912597964915516680706559]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 116346983563536960423524333867672417441343856411267639231446659346784448375121430482816126410663601025180239726080433556891857073939810416521552192650701584762947422276499478052884603355371359955239794379856986486386293350382165659582973056473654820781271945657633206823113733285756407628618690225040373350083919826729332472880795721408240822822900295167961223111338323893784657487919135083434912055308686061000428560497058330212360184579025831542815005152039223436097933150401189965602105958978057655770120231000099343903185250174426485794121694032081680465215431451729264033135823388414749353563814017474900722013012743395792490603641085070460100743187492802144421958262658293381261464381209686690353474282653100033843341883674405217507605870487903046253035956271056625665221679459637049886920888695759550130730345235368883187685825930862335289086422057513721741361805673790826183620379397857606329558347081630654498686151444979687700612511416429491099557828654309323640758355265948956418466577146495152115918013269372526884258554018702580551283223225870278916830825277575882775646416662976933344652044248038595621994861176526452519604592522507146470579648157721467706215335888645744196180288911927311706889157303989013998337659315171188672805338674609783242031317246729420630758880994448374540609064654966382003633221317188564705246836069874137267137285787073141021768304132699956160086127107905993153640740157214667174927908969700232462955565426845995884999938408753129030004422724773892827369663821906428950072878232868609747597872278648190363336517437323293280630397613533599656184645657862315980284679746834933129021586697743661531390463805459931273178856124308190505767865884586829348807499851472137018392035813758639249372220451406209363379612130938840212262786097709419211281578823709818665594565470148564627724160865871407204038870805343365365912285649678718686225590874292335129186632446298884116888739888406724854679874736803265998775258956698296112421287559614752005823158405118464915335837985439284554546468030208078995710251363493074921263678571206015704985240374654241309314381398915406618946585567436434401923397179532365184936440559806858047037549902088054955347270241244971534814098824480481952968423839335153918596269660865547922719729694371862117579986215525405382160941838142234426217299012937727992077242277741553836830620949081562701471076505269914704726887440813449095980270842813587290366250993493134766305628949218180974886354994958697684122841153837212125810416830135495746891740855498006581589862956650073870863725362060014717518374273951934843859205434266292058770754959512046612982089878392173257478033771586106897510565180724535135168450410134451030799990299830004111684178456677099788671482762218766441263194250952299123752319987812103450878768215461848085274162182920060706804426074578268275389097226753951936784715999150620009056602255809590097936034718175923919684197676890593440562774507380294325204212489635687231615118742581849593725607858731887260586944807960375985499717142894090653474584930038259332338921085035700239283213341762168700523950107566520545112051211479125476149615195672548034543324273981927734095245001759784855323533556855653633246457263873066529201743832183988577784832493366953679053453030190111722734574896467722736125377663649784592178865018348862429525448029866539205749999342769434930605557740689034943715376458428641705155791757829704710768058699166469781505227822822631715353226334864586879156627586487232934676143796355801419237561283336473039961952232680684564078933470898787011913596788387771412057340753424969171031209230445586153584871159687342692745085249780722863209761277515384699163664261208044938249208039043889138904520219213050335034146145801791444647621129586301890991123943609454540626003301281546382382881893906989721675081672485138438964272608)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [11463971550274750627710073060590542659616512512,85080896432395979681468193672747457025,85080734143368688331677951454622816770,85080734083947566003203784101304637955,93912587309125650588149688919315471117452165257732,70456386216586847059251190246918003205,696981374102783355927101626057038639700486,14274186705065594804948363146619334659224279559,168827047389984012901430494743325579813,769333741176549439098996199056395288758203559084726929,37339633152170874706580,276871612173769171545463445,276871612173775768615230102,226095842306254599969643163,170826325604291776864447805587153492637,2268132247813176961412035648158,170826325485402379377663697876602591905,2436534410725430145565474986658,2228558066273847025726026193572,1399390646101400471133329278636534839909046,2060143812922481788996877982593,696982703574187846202461666431055875578760,307104351141907755173976970,461847149182795861154798476,1399406600488678829858914312498543060327312,170824378393929785834340442303301688209,93911516579318921016999292037069913606506576354194,1399390647480564699218134519078454090537875,290167582454021683920018324,93911739766464589453092353899239162254234270309270,170826406763652843443278532055343307671,93911516579318921016999292037069913606506576354201,305894243703966059134753690,19797890041790804217986280237177757,299839283726515924628970399,290167876593017188352826272,290167877169581299045276577,2436487257009934310518014188451,11463868093800165593079917655764483985584429989,296213834703536110908840871,2416740668871193653455987448744,20852832855680223196594833511160747,1822466577016127052733388954540,11463808192801822812573395162402100766733507503,1842265156787323341012868406192,285340734711847580704873393,217632032502421442363268018,2436525943521749829174854392755,2387025266911683102404143881140,276871169560024181851691957,24339485790008722218605243905121206,305885389230764286928853944,11463938873862200030859836286708691779041369017,295005647258153567937764282,37634727007558166059963,25680894486230087539648,22433835009961551174594,290167877601926863272844227,20203696714369596246749858442812358,308312981777786339131890631,291385954105731089848114122,1372180684819442497272825114518492808092619,2832519253416520878227651763149,2971186667866800910915966475216,769327164419159667312408014427966064954438839638170579,11463938871867870803722332417542866445102750676,310730685662932197788752853,2069076316738061166547399852491743299541974,2228553225847373301059013876695,297422760703314519340653529,11463938880508421149326350424978800449154456539,2297839181240535336186712071132,19797771191084109182061381291383775,279289021235262444668558305,275666523384999464892767203,276871759909884336914471908,301050276284162521898818533,2238421687165529787589800860647,2416716485631804297076852038632,93912854885404913090339470316381623465661525662699,296214573077765996479421422,94229994479,227305210955813391914638320,11463938869209415109272620014291252227450870769,276871169560024183193869298,37930559319124327373812,162184639830051325739460424228714716149,302259202175839142352952310,2693850619857224027070871641080,253902021709162212166835193,299838398426915574646610939,301049538324314381729176573,93911516187266441131163533795653370468912569916414,3109815400085126236027799542783]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 259707714440803948479858256833745104808754683666523996616689617764616343300739770764696326177628623077523740816388897790931111305025375330755692235669377024205713224850912769862000948031560516491523848582938731047420519644514279404490374207166234515114317315290257037740227690795327732128967501334205902624973714300771908279610544509887139568894090053073129137233987545391172356071116573884784781883843893420491544737956904666757557264940535714593434202266489082907440039300052108672638186189534413842049258581162783776826769744241938610950593137604654665856728889998147020605842178924301063006555161905636591486288115045580120273940258423092178580763802858414331212178192172089184419896119526316933434927213541389116343631711253903708454166445270470136886796482219612221231402900866427937611249744336740923974261013376559720403398937039466136057469617796690507100021552475534822272334954255013426907303503121903394042816997476452330652222571883694258297062872178900034049659579143235498576962997590943032250699772535630594612992627081044149333860782606723580885375637322672134440397170019006624083243111673193018098965351775694409030841911161375459776740475192317820486832292413495634112856852772227339015016063421758763922601865632963456369289188566667451461068478890132351059327345995259433171743915212271712892055249553296262704313905475095456806547386247535877698013933965300043482060482602141718648060206209187369637256196076633002652428114538980389331883817415371658584145876389164977408990823153974769084377702321490485733364008199428438220372070721678382305102220730894326825246566099761126551385862449117581311226403848783776954772614287009908003474527945635377181037871145101174481824018279896026620882996292516341542051762140957141112488966178991162280064864184014158690462346005769069410894053178530842363687770839348364577570062708901969910370831409269217827753404561533307517277517449913940121392063240055488635069304875028269514058994481403369056362039354810875880219277540747350031991624275309986531116752091594515761337520451477620370511809365011607365572373702756737862820883433615612307911755527902907600420129575100289313682768980900829456729909886569556312667965856094682531299354924981310960050177964864310477247888065026349198329086677810141089623613745403157986913721925373615589163262259123981886097859862601367038426472201944915062651539159414415924055047593811343656133448172473426349339457149488345352488593280925325988416701485204494912700165318167676227971209228940010337698916688164579244569506033346317881688686598431622528731288033075005804556558002569146108638518723443195073643985425213761462768716471886128567018549897302545516914428815991187989853966137380272833851123401551860891145080145156827171288361594901907394742096026938385832376574018746653020110680381588434673035802462941735691557049058132257619284509026781888870031005946735008162562431619688028044351334532745255417453421715563114661520077749600023971445862629626603642441341410255642807016371491169588574699577915087572142624571899038747043476866397626767124493699483210762152944539207015587335931084126972342865167651123081943359806088886887590592175741380651425491669164675370094903724115092343106206872873851823421761638862891897123530374)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3109815400085126236027799641088,3119687488328099291270843735041,24015403058946036005546125238115338,265995560126407549630192651,4169507788863406813614908382220,307088411101245885639859213,191031531319292801675959310,23204007592449162097017086804532239,3109849250008075445639591140368,1109328481019049873395005070356,1339503611224640976504080513083081382501398,30107896902154591837207,2436495720228649482054496197656,284124281611710407660215322,11062498205793928542315342685693573770711440412,261214153717245681283727374615908064285,258555697725675849537919760495347375134,266531065700385344775342602857029442591,271183363685632550331803122609697463328,263207995710923055094380280248015395873,269189521691955176522447412019276946466,258555697725675849539216955537034189859,261214153717245681285024569657594879012,271847977683525008266957831098150820901,2139866347251726148360784978741946649320487,93911516187266441131599329797829631658528323279912,1399390640665090703031510222139627211791401,93911516187266441131718186550187395827460982643754,295009779797226828402891820,769323140918340678661844142424437593232071990066748462,56377825827973983312943,290168910709783553533025329,299840317266700586930936883,295005647258153567938288692,168167463429681738999859599995532254268,227304768017763045266857021,2476177510334664025948669975616,769327164419159672629319987658066974587994539931737157,19959772942531243344146863953222726,422945697424464450794442169912478157427477454053311562819604847696,11463835420708088312314465816254030446383864913,297423351251339651318586450,2416686261453242200233012403283,19878583880573357099700322149080153,51628672048511025553984875135761818264912600000878597767699546,2466273990020326920764349258843,2466271563903627561578576092253,1822468994720084232015351913568,1399390645533473192773487583011916113124452,1822468996195931855299094813797,93912230382854967414335478965782859984111754812519,25962128096456822802567497016450153,950852806093569372071737760876,104509320682410539122826631718275898263069758987373,2129479336930903436314551295087,6302364048786173482967905903523572188916972810969468017778,302264220284781517737892979,20643184194665765494247309337791622094092293048694035829383168809428727759020537093250,290171271694831420379241603,494461876635448870141303940,6302295194155258683156547177481332432911014891342051318919,22433835009961551109256,37931063953182185495689,296219591114641966700993675,302264663042668083249224844,3763492480381300654490329717904,20852595154266539093888696652930193,2416677798529620899475105619091,2337507670653596743769121791124,93911516535761448904352067089255332893188001635480,2456330566888990515666221800604,31436566948994058132639,1792741509553738363145053379748,301057360662522765765614761,11463938873862037731955620252959306845208976555,2297839180797813474023931681964,769331914299459212681242664677768390138314764292988081,696981374102545643634264981916586035649716,28383337886331362593718434326723061589071211911338316996506947604660001976,297428959638095574791593149,37635645818847963880638,2337458098201018016699395513535,3297028567968914626,2228560480287986919146734951620,102317246523476110492938757676778194543122105965768,22717170333583424789534391629159625,45168492816808417753516461703818696503120460949992868773976742355766811873,257527913670236370182446306,263872609708815513029985421266973236452,51628402314339557356236479006266678220477847874863644951452904,310731571322820520108891369,2297839181240535331790813043946,308311210656097713647492331,93911516568415927164628936117069119268114455338224,169496691425450936770208268544189799666,217631442692999842339888371,1604554069186609381551642025204,17282643431280419404746526927559926,11463808172863159476985728785513387192724495609,93911516568433209319183330450282684769608251481338,473913090099949039000689915,6302295193424552509550265034227036867833641571150839946494,6302367041941437539126124424228352958559625138433666063615,769325703140731260812237643085947649865892238286396673,1399390647561714144673369892963829094554882,11463868092471262185185395356897457965312253190,36749301304219057396999,15416453767772203485967539201744139,2466273990020326973545471810828,1399406600813237027819972972585314149735695,2495908376828678385356880092438,92813561641212474171647025415601311647337517161757,6239033039669561846287802067350551610269269467332628507462113685756962010529481329553893996182641857439931690,28383337892913380823003265802895737353247926566085517713570980746833173809,2307781390870665064049204206898,307091953344616543834381620,275659882034579010687376694,1285030515159586109936351454548745961807168,20122260003954167528436735651093826,90621576799604349828506990686316702010875557190984,275661800676214423111212361,6302295192328381669169996343467569535487855277822856142162,301050276284162521898294611,422944693210810374879498590866066015831879900777771785759407742295,11463938880509394724800412733710738537592659288,297422908529473087269969241,11463808170204216687773533067771024634573102431,6302340103543347453454494054351272965335978768170683899232,769323143460968679789421559795636205216661130844839268,20852694189455365431303492068089264,31436548934595548847538,51628770161163868612992340970988079276617820862644358973660660,5621543846394285670192110183795445740291530001253630028927962398498303]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 31459095786043698470710651119143198042180305799682371438779016256990524816941131242574888502883834931083152358975878877992346719940427493774076351153952023246412979006848310477793893758108355873915250538863268501051834394274309758148775061111192965176822715088166001139443667889520592554746542876364982026706820848683381571963097273297428707518701289020815503412300171021634110921520291322494581306401637714424890686097134837234384324629065637422147028143858321732208070707223244633672302910510340010317511480828099934856150952515848352210500675877182404195105927503354477075944410438003799266373439487542837914964320560296848850566153106016107857002761242329761645825876548074981388828873998137201868502021841789982728915117445629029823993959418028925589384961448734422474178162343539094943846980491479428885553326558585435356136499907735864311927731925886459618990792810516340007561589811640656108428714019899617200451140255366351553334959207267082105222161919388495790164716260691193371638399063743713939977926555486842052476706925850407216483770541163600571196226057970133802573435109888716930357761250366351007791922643913366777953408041339258119638319333577976106211377447330438127115526508078274109505556292891463712126810181194339212513281254984886912721187657525495945820180151873667760782013333423689073077113932078172159961337563272918187497431740486349211295403075915190423249064894379178654054369646389950484837564572722988898262079847742230380401811563966058586942512594876894245469998947131861091126768066591801527069010559709882560185537979330042026071268491639419837567832771459738698354767814468147193603163720123755840194806561568154053727211496323826406788303609211834429954829017103411784405463868847044536680773464872285964198047869878975072878480296939548076943012470193384052137290360681198510156923549863087633953335137624883621594707471466756164540881486137565990616557723217895559151160568813847381042072206125091884025096945535723395052937996429666172896306706630803085166715364307052800902081847595983364589604899858118965611560206861195681701172848738097802817542485064138716726511483138759928812170305383722615004125998252079847898645415525020333699731257395394264205069584234630500335135239321628847355193093781089005735109994374685604593448641341024572056387048486923354702240865285846602886554125879871599222113359680620055829454089533791517089591628045928957927904093739616700051721020301461871048033816889380831835636834775110969912703566471984806963776448631935484924786249558746903218221888398951819240290874639971219874484504216362327373257445773351004632040505566361140083139789737553282043667674543945540250181536705633871962431222332152302665161712107758366737026075696265069892461327999240400860414091659363484228437469165413764141296879331827446516788394658135639101316029727671747418199864580143532070180284127712677092443748003697550606588686516687088993112120559951930007998060011638273349841179823581535684119471192025764687624205783276575773155978289803523086091390508261875634420975769117530755254880092538365461305431689930818743196390388497463222914885820476198146156970443406220713331151549233733684851441057318592825894010601390740179973122692571615828717877782857085038431234828533839086996422966497962299637704588684228805729541522952982257299080815194120342994136432863612304)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [6302295193424552509550265034286461616496798668233522028098,93912185781343966670087699724767814182718861352525,1355807253637117919983243959011779775307393,6302340107563948854303558984981717902876647882833336901321,344690773634618473839701886194255304602878470039534776490788691883077054701267,232516303910888521050215802436950295912220885958287078447782490723161515925238,19960307762851802840660115499065080,85080734143368687593267697174912048890,6302343096698343895221159470920910803610928167162115268348,6302358068322945379546103959551992679347011399320637808382,6302361061478298633235280278419446212157468179531956756236,6302328130921666791643117189038641306002791481101363191566,127827493500069990801769974962186404689356751722272035482858937042125978153057550469078897,19554471362786811105965016199896948,3464756342755590755475406239594902032561511575024738447344329228296055,51628892775772914695019951896939483299218999222100078334844802,11463835420708088242986196543413753617547566981,51628794663133590392342432697799187313159513277390019263733639,6302385009279466375149358320192354181612399229106348924817,127827493440774486585351856886938779625715458765811111501528129877372567400306536478580728,51628402290383351840603058560405474187778978376865760236150778,760329427314016362554765690036983458907208098404802557,2357641076417722350269533681562289815166975]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 8803277801208063643074910825220631422889655254026750091246542618013035850927478749271469956510941559208046391832101697175682435708255995869639018282949701920985570284665102358085047189647752906760954220433539534120467373015640032613116342404455464769043099176138126092016024381029672863078183176588401286442193878177122537108382548928809456656817412031465766240614079474788746116851370741809687704691835701243333590585974364341563299008884485345201423980510432521512875760210495094391518150973876446677281147819916821551437601174922542628929250043055047107719588823554038867995641292557224954241436129386923026517035549130703908033497627970489977512942900250783834403067526941041032579426912615828907222037703764395777485816205633181239976626334477476900719201907968116915516737812507992640744567078819122658450548295464737089133045267337999820450460872088997211383399915525376756422020544036331485328945552202541310210282578586948849816663096168011455816223937642961264350968575074477491726791414348291927557961600293525783274010443231719796217548422047986880989371591561342300137175030063098571247416836391313212628120082249999934218714082003603815620828388745315877867593364624753789073444012509390275713279705131600495905533756660712019858152510824444612802457946320027653485477018441244529996803678300933396333192703311358304240922674254393264649543210235686622046325551983064265608241522065182955855073589237077802172016214178989156568957520127014494440997773596240007778170236068737781439733934338035611989337091997077584621583549301420392025112318393543713094231940700975922788381739633851928953454407979881076597686169610819939557022597965144949745302361996206275433736737317552314143794773227129621668045362699902450466304579620253828418961518277725380800307573901616071238736515374102662539718821196718589956958456623424817357465538831481325199620167920684921721293981165416840308559783964294752800090456293906688164554725908640830440206114677164165158866591870871333712316889598672747540342362914150722252590479668519523765078499281047969348536633146271436529598163613812466098296602725894230700827123991324902544658992170611735817511643643368700104265165458858371806514148039591503787205984702129797940522038637086860500629634261291359731008758820028619081130776688244530590120490133473446457951825442139282159279422366793354521268726646380293797546171039250911447224938477534800862317706275531512374830282582150468285512285304952052370827584283419276726817363541548487756409723006491125973826530629300247355301168347079375102720232916659593467377839785452865079704620519714727163548534258415300687161361450723189482427458819869950742387434116123773813341585072291226250921270350619851888866188459106619650522494980873367097711697478670140010101941343141914933664973464290097256424485799503987565)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [85080734143368687593267697176254226543,11463835420708088302410945501754815465077088369,93911739766459935207530307197322945425082569728115,256314706512447442462744714,279288873571240062810693771,6228816243121226863909629223116287410403103902066188361875,6302328134211785162442189553921163170999388806127963086999,4107749086650343577,2228535091960331296396007841951,90622558043256196671081654172441470983612318785754,742390592537092864819801360378029090948792749053092060,6302328130921934438696458901769338437672577950711228047683,37487135018548069376325,33650104057087244509510,5709682307680071572554312752280462412087304520,24015472387221949565587707439227209,189995447900543423990989951632488748456928948940869923109743576050488645475991121714946382,307091953200501355758264655,170825757577926222984795489550280040785,301050128710209930880229714,6302367045962128137506147315300554529405266180981969035603,15173064852528383440886769256276313,11463895317719071851832304172673666627329859930,1742414550712543359723908406505595391975775,272039745962226158515560803,3783299521305122723869572931945,93912230442754636610200295994454255920762922213767,22716853391916786698027702912459194,256317954652655673729917372,3464741531004225887137314205221303718598045704437887271580369389789630,769334107578059860247724404320355735060107327771779528,696981373615767788967370575634326090686923,257528799204034895367741903,232515972627063875103203045423418942569862439969806967074321579730683416191450,223678285706797921700946395,232515972627063875103203045423418942569862439969806965865395760116054241485288,257528356446190115055903209,232515972627063875103129458698693200720459034278629361028968527854542779064814,299839136603022268500156911,257528208872217734170649072,1047158847680933315814396479344409922339561930635383988861674458967662642555673307404787556863]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1735324755344532488739637692071369644518795975686955716106216798536105107252129352958628454163892117623006366378521758714676811248408214316495390655309003878624355394194845954026647663328365585553397606952577366626439183219839205612271659577954169639454338297941410123146504543815156969906912705305251489274448996455195344975875418796888714016383090458368471025645201698625357715320404520645931829346977301826258466944442600487008884861317483273857772032410252413959350567579184149010372668388622374169702793673382086916342385856402789098881661748946305201958640774349704775006452056417939291777115465224046626697386907140424459109351298873785261625996858708649996467249252807941773232230044104589736834595439703092618645354136289332590710824964120227617463549868861515378635387623138395318524774627144974858278495077044311598827708688087073612556778997867917726014082875199350615562336846887568932936289360368584248683448097865838733199925398175665909921423850352165556517547302209372300937291511954602968582981037727847598989086008285650420271709802440844611656342754749284709912977301989165589765127244636013612206266187598762546566862487832111862855248157018640099715411560056137023959944806739124224277688735978576754299318901667208483484784750910912282588889233889119296125901247522301688821963960423470663580538482107072265148631711079613087215503709312953263660459731390780463055633985985337551989452988621256897190359801198035646052678477717666055520870354213108137237266514283895676687301572942461142465192735200898161634904504528645019256576194582918137485978207077368484336568648477514400180094973943892697734448570864473782726962602335508776588692370873346837060168709389403177916223183773714120189283858495649854697005196900484464756032977982461266226820445877427138485219920008088467945953988437551267873792458100382451893471740335369431247629322405866315610463460708142427930776516157080588883314220110120851611352841491796311826607884466484656712675821011817298907800247544332549526940571674512422046671442166537137991193861891447362388387017083811876917808883533940320560811599267562834067431889220992244692224398411796055188852664830777832796021916696827294575421829794232597271515612768219874290698837263304274103976805805880789331097051545308502773515688397150644665398153520620152573032005099459975462604101680374291347107414275073219681686576590081281706263610898221154014632192128974001227510906671436736093198113772932035392170517543353990241015781905617633485555663600071814057270712302943075409057123346345880919023190662484637124210317396077551199344233171354619904014974923530785430119692760555434018607333536380896870726085275354654843017828763827493955610460307381205200351732490065329383746433718627321648768827568814599971128262217280661226761844684926183620765813467100567821750446042121107948272845041390933547075114945258804306535253249646311674340754356370569636032556551020318466836785263010416666437598400899291895957149)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [302259054529800367040471657,297423793973223808626893419,72450228210301701258760147431847207559,297422760919513692418056903,473914123135642561435083476,769327164419181450036188830782389946004953361781007118,79752000473272843478531959034155636340330947995734056003379985,2456330566888990515668637721363,31436512846421143692060,6302295204020796213903881990615577885142117832647051748126,31731696813386354172703,36749967916137334842144,37339507038185021809441,37339525052583531094818,27747164064665387049763,33208012896797813875492,36750166096499361030949,34831578539479455081254,259946208121448173377921831,168167463429672066854568107936870703912,259946060457416992473522985,285340291827831633759871786,1399406600813237027826613800407869123207979,1399406600569808447720011389515929394619180,11463971543628529429970661873337951386221421357,11463835420710441309512976952798211107701924654,1881891329073755308344841184047,10385802025136883935279261779665712,10385831759876785952599403114963761,11463938871868195738249235028630635067469210418,84416120105873029470470410794578518836,1372160081785507831076795105509058462753589,12489898257260267394153936120323303738756768567,23192803698796804686400140580137786676871209587508535535857370123350664730955947483960,33797804233626825139002,14168810935221840749372,170824053617833817710264332450040128320,11062498205793928413562320617661465985321411393,2466237717670549623838492697412,297428516934256595875504965,295005499630151183516181318,11463808186819647774616032820687623855663489865,769328991296217225294520578009772184445633674908017483,2545513032424336043826134098764,11463971548945603791274128014544797356265055055,14273859984150546404214073169727149656487240530,51628402038937473270972809245671838191121888395688416253879149,170825919995723456494728452054715999100,2466273990020326973540907393917,310727143023148019656303487,298637885547795384210629505,93912587194757540302453704918684266522130333049731,232516856212382278999955367276738119121961613238103210555852008033476890502060,1904778086091835629567634368731038671847109535646541500873539649828257088649733107,6302343096698343895222489266853877601263106078737817936885,20122259995491243817070573943301112,5136292784584025307665597454026800839805454064121022877896529456800762,3464749758527748186811765709559329049820105044951979105446251111916543]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 347779084861275876696410170265566817325256962060420680174521378354218736721451749154637989222265247895580216790123736322943255865396058429036779494641944427030368588605328890509471108926507824381317553746179468080557503979940762457296364105343530564390692399966158006473448498922311190684658881914581548586624713584156039547172140650697031676156203477461222291307641398375978281186743828384198076056097982189905573992091995785451697390116407095479938539662416992762986415526978678953652655824877253768659570711271423792803335999895890892710833373549847831459829194862790781343468044527395706052660429849633010730896973110979844869620478822761882566470603436382002170698281156920889178983866951885344483878254405434212493323577804991427294258363396091753214424821785439763646533928449480096908266414528686178102618208043337500082071096748231345279064418047614649356559649171383217560627441871641860283846473939656875402770556862707974867511866152103546989637490452386117732922774825105131920692076126791008634710838750577709253531887597779198335529876934777179684650889828362664949719377819002818917295683496009300388399119256163752950463136450193958346592426153616288408501096605164899945645211401288395409705100685030472607832038528731350385612570745382232233970732985441166046761444295903469724526100289030960062797631175040131941054634172509647917954945300892772543081119193710450373058266522418612060593710711652196338622273964342841752047342506535094438148023308455794114660324721064340619447719552698947299538975573856604033648959308515536322991894314868819611724593403436718104811417431396379943898274703770289853478332388027337119259176577876900209248911811732854675469194184040354381699670146960653332854966682140859405972748055684060837831489693563684883478775875059891403810745967160223302761134157385890447122204476606269759536262363585745061706179531178608006617888582640003467376893908660278842022273508610256808652961919581637460653820613298122488230514774583063923684927605811948155824424655038149787293032383871984512732540676143591582440478077576299348573165044949817330210649434376900425522790622852329077966255503673691593516808021455169743844235791339203709619733525848250493495945067360975831387878974822338604501902170741400280415047762763879263550286066599422598661392680895101598955347950874017962369855470300689356371918790637805392982778729391931724082381407906516977048893499036953139883139161484721539449185020873295734402985917409574051943662120444280377723097980688634773947189353024617236468231017562741364349126153175945415119576496130190513725837865545752129044772524730286163247668928020789856262087590919792418230603359347293616706361062534237862166592331603696300825483599900228717477262117555656470971183650917257358979873416183009515343129393529046845272533056249301705883803894448654382593296952992123592658909632725808936261561829220564694408526713082012486391575726744913095557369185996666858108815592004022343111783441753384865842904268824553725458114112313652926137280245316361739481522750866734331457317809482524123622948777581647434079306349053689)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [36602447800010035340627,301058835699517911549027675,2476177510334555939558418130268,264781763735840319162918239,307102578254869648411501974,6302295194155258672267511435743906553597385329545520784826,2377054044537694143150382392774,286548627387671304760993223,6302295194155258710388441370555439291979023790654891140560,6302295194155392531193186166499334752530640837548801172948,11463857198781194142292346898817332605449938390,51629113476082887212603297592478073184503812081197449841911264,3464762925577289080390194681431177500015645883352411451537105018070515,28383337881392638474595851321075646531556875674792779402538365647795955199]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1133925526780150314197901480612230388549310443584922043850818162900514273795024053486815099946845320940112774069438056806198332742569996352835521335347718850233592183469501732480431735709010859589966509034869390935060976951722809891981944104428510106873432833046343877375001653111648989830819469548612192794655223554628859335545667365213992190312312607805795998916123550023167799167377604411141638667200648059625234381215219747389649751291262607236290601645236290666340108492568069209277945002987422776799399991217610122784066601995507941013151059599042893450922616204983908938208442190875044777412435525419216392009914284745143653353040592736549369380026660124621821155819781926462175305854852038622260068115042768355145458315846603920520592384677997576024986017183074166445414252599554173296624047026812300366411261465925026619353224022668084002484733261866646139297083049454013557406019903675515640839808776223872109964848573678249264829395144558378196916665594841203877882277629155221231049770791850561917396533493001599467167919460574549209924523842293233496675924271962633936698053028520589814350535862718540276885481464320890173272185341346734273170654538194482461376575961078198405187779766751848359778688727168616906432197184879668180552667151848389192241080452909373766550988154274904645874729299168992852312558370941462623515142705561641258963066445684981155913717274974312660161903058127383827985258634254804169335583518852453455080392788548618584238789645466515426175994817978522105608340950207426093443299089984229345938600547375662541683196372346460534238445236751417309030180234915737608868144443850545512450695398441014419295833535634300835243362062520994380631188749708677684113659810781549143527324344148621551810843995322589562358321884443843077764519343665260660786677519488063210936070564140367540400005776746580083348654794431214930855656821919083084500237407619798499814080271383199649227687836023049250238253753155444734303613996941157527793509629527954059070447270101480625875511522895710394125480302362086591768695209373330871791426240564574219472598877341220935868172787897778691087112230910480593865724018418401708811692162816788826092115571548010901704767118058181378904144623472131838805054385876003088152717730405940768911609849564240158407623228530217852568194385826236342517800275778727273149580353769773267834985958208908997118671014256109574813163038656739034997009927551494050209441249804324462301339916699570531266126413548209344607187242336626631335666745116415485633468807479451465957753560005024683718127351451927589456727173189743861224306604538159197157441586858806798608780628680497179251771896438382467926879798357535833825514356587227327321884492977866229471388582802635259409868386645191182439122623425092739362818342044552806175091652824013977172531958516561596391885732)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [276871759891869938404861500,3109852884902137712962876286525,93911516579318920854740015204167057181644487042627,164844231250270890557362369942523749958,20852664478908886487088457955419719,769324606791435901014663607325243675757434196861658699,20852783346543937684947298684773964,276871759909884330202277454,154206675261193696308501428277889607248,93912587194760863940410051186245882001929618990678,20447016290455841378974566117942872,295005647204103772118820441,295005056854223827994551899,35130341737965144285558032160433756,2367221859996695764190116357726,93911739766451959839615022451191563667159184320095,167502200929530090801243688399400019552,276875449258699078823487073,1633520203991243121337608804042063056119400,259947093583189105867466345,251482546468226288100484721,28383378301559955746136956474722758239770851001795228188092621705941264099,18580479937245705474918382355392268,232516635302552953665929201335093870310991943344507087783409257546149310408466,232516635046379157472353947440929058540323898022790063548215112784316707284770,222469359995307095705200420,2297839181240535336194228266860,70455412472758985807693058785398695789,51628696568441140775946899810299552202318284107747367685367663,30911660040108546434440618560202608,6302376028351860451519671894798189811491428314894749411188,11240904170040872927755462138354692151061555068,422942282288669825237538252388868602606211342134471057817436334039,3464743176508783217326111155447471513447918854827699777087695156586459,2416686261896018120989047171036,1047160340257815532172708207512715427531179622419909781677148607833962077577584985709803907071]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 63743274455391850136464653089578872811584131097215052918625156749337060981791328254518865004562806721298140764678632040298744711699034714629440094810716288913790208271452271387476305438339258782692512528753725865224259998484798023401889103511536455579185831865139435038353939497746585758597309187727467332215309593187710129568293997160067971333677141372273292218982911231810607955239388471098401821757055669339532892880502223242908650389484861263184843443659197431951213902324109977758822008478234645377314791987946036488143468592263032805695832944358629970480030149123399572078209612498273586424266421789437224464114009011472935726465838768624973491183625691203335721178833850815909890686438084351096058338393389496976440762985309478716889450469587162219802474952437814761146877978856575898187196384883186456684991145366778235921797719212097134813265573544555886515087234429354331537498817800289139154024630093991392602830289278951038545712605230032565978255343566909747920591994746688448995750132383162840196494329422076990064013744876377792510989405769682914453819407145075784216472772256426432115270137697440993820700374634986554803647767569539435769699222635440583066922051034513186738808285251566274706184638499743277019913178949994304878111267853712001313001289908065383314783596286096075882569869116345594239227450795563375614664840374765301177141924603411492285184898227084778715591264857164349395285050363428157445816794045284751316159846301563732359022392983213660363802952498009667790349038681668311809422644105407527037912706353374803074035974672531546482743229662270178556998709614280573606072970568308346634775552077723263686248501691528850878779951415569574682819902670303107273144726610784855124803224954036906067219372567629448204849844217129201805651872652385055849366983118764256677855708717346998071244860083992814553292266559044836897707424312513588265275525431264774624272749313007373259773999908112547534562744946653579436658031009787014197714262141213532004780461771731750204040724896045207116273357313186695204151600636688831945205900457905499031397415292392883197456183466912261276958796785808872080110986571425593428612088631336811763143374922820267275524480365817472556413306423863979173904748551015965871055797963418022784580473048826253304446644530563588146766859339774129884132737318853745555185542349540091569300779473358905507854180535242418373267809980329463820003973673506014435079689691435691041414561661044565036061167902053233108611330892340440952202350644096324354950541152161041886895930399830506890093628981107438254038752504094633832152655733911425267078237348600547879726026392662456032682853200786116731726631092045550790053999891856704643258204557163602891422720193198857256076925641174731748579861821164718282012190458391608386312140722784442673196579947237947578330327994396570135777962418161571765758383890040183941328935696147332358713396215980313090050343277481290837344143766277600091635740400823820125897526329)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1742346751646820322385581551928058449930281,1372178030095919432084833139194510875666550,33797804220431612356727,11463911646620061444117195817626259624662935672,93912631926946942480981980204389499141064758929531,6302331124077287692376330543249457055947056161097115412631,151546921076557315087465407751392012441,307098446130153936842041499,252573928226992393530623672071119349917,1047157852548793273185121626111027229824359136616588546615848480245032553546179063870296860833,163514354633383330987262670050824366243,275656339322847180016232612,299844891194440768168044709,51628990870460250839782542829194340882443803048501355751156099,6302295194155258596042267160071098120172072462473958959495,19797731541939723078021076520544648,257528946796050267701946762,769323140606086675115264167935927335400189817583184268,301050276302181319259105696,257528356446190116398082465,1047163324197285870275643821035311927499534340614619061903307565999824170625967720354143971752,299840317194642992893012394,256321348637542010306767275,422942081593164555535953755254726888367339998068807125812161030578,290166991869980949062920664,51628990807584987026689374377346852288419279355708636098636251,15603905025984742849985397223834132249976281510912741408003617444275098629629541263871]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 49243985026903166899910562036804341795990658185093679075177368979701691878182345937776519068406995355162687638423772381780752392874276552045180408901706072090522307967825704531767195873447759887547390643943036221965630150214563719427499071771093763206138123065074984949464326309944689726372078216996154699104696216584735695427876925211495278089793077865818040954705051692228208948798192113590950759760718229715403007717575650905856162620120136366218618784397371251611462119731216049772953504335183411498106377187596844459723522964204224072509845011589009699348112591808829445734213604023517870444585923881165729974229707174762237619511614818034607067478482259704888616044096560892406605537991941970430219022706622548457053680703295881150723738465106353009954274687023332733901111003865262470839758623688061114390359153472295432839678695264356857156260432412191687751259503984879440972340437726100619600524307491963948515695198424911976499223438048546726784266661159495966117566007443270764184755775933846856781344976864034971682116965717854830003244971928428490888040180162823486420407307640593964047185773032180031533890680820503099210072917522685238430639874260134283506147174320570955120852236508846542935126040918448353541569452206510771361894155334805544446055569394426928667189909737785307727057910214847666666731171131198004368123252813760827795336483057775465153539728666883600807800287636651078977850789951142402704480279793212130908154392427633472907280975185872098480319451385225736783263947989553769237257742896802691872697481277226653900313056079511893800511792246771743417739631425058024818579089360580181489523867190655475567697655009704369628843183905233011847848984389137696904755419184037834491211246809153104478162813055127162970073170849416378535070829688102996539731355688806460182129640169760781705540111824905609905709360973966810543620174050471940234855880916333422187218940481923692166194875856523644249226815603919773665292091444674279320867735463364680294565799803614619687519161923442826819384098185163020744711932626261185973734318583030953255352302632363493266354577461681188360338570066285186472545926185291543491243316049967061919856674884879391343223670145515259889023196025009966117563730667609191075342032572008633720173502100704058142782558120326468653387288961518287189633136993233842543057087819199362742581716388662440263846538531976219919793433869361845838975317294051140857786987991070056538840821782209320459956135290304461503307795491633889248619753134264189996097096171129087237818914536989581870574735732133235391472059977631064526381715060178606150518606095479803774221340392939114565266301073379602285426727166065831501871529479626997774662920738171586799066932584551241363621815287348289608807706143291072984972944796135503967336653108437877338274697906562947013356078028196195683916950095027876973007058587042616336316555513491679644632445063048246347148)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [305894243776030252389771982,1399409258376386577673953131167817655659217,24339961177118580614634365438307026,473909547334149812540025555,1399393972254405339368003789355897922792152,2387028896198043255503705385690,222469359995293901565766363,93911516579318919718895323316219719872311003622111,61149518437970387446862592061469240032,47818763451842084833089592952530500694713756997266887775806561533301795555,252573441607618231214372233678394141413,5709671416650001182430174320750046927195122407,261154690966963866065611496,2228553225847589487036609440489,526613087456193161745887909236811803270631291191150633521521797867,290168910637725959495101165,25475964284228668315058909844974318,19797929608717460338546900405562098,2387025266911773189790659455731,2386991415808124235677608487668,2139382854588404916955612621557,304682957223349409549298423,20528274684314352480884928457845498,301049243176385011509766908,2486009695022209477409674767104,276877220794718876200479490,2822658050523853139839573469956,114733454310287781233566183637665365503833002552070,23319422840687685446408,31731822944967077964554,379619974628471217819822859,388082455365773622042766092,276871612317917347922946833,2476164204180808097878546819858,93912587309124985649514400559180950002755589122839,93912587276453225234376056733079162059626938542879,37931099981979204463393,93911516214494347884243388433760155354057279974179,18499786108131754740537671220308778,279289906697023172663290668,301050276248127125394172717,3109856503562993133414639053615,6302295169672296020932377053812420738496528514333736348467,422945295886103834715521091003523566192678210153863812936227105599,418008177944853825535941361170959076700013361813352777978999647044,10973262587139491819096032550400008889999764293,18824057038719933631408865756588871,11463895317054457853939846236221763097189690184,11463895313066449239091506627258859222619138889,25962752096817538851017276697520970,28383014182652949284825904504981545792553549177727309610142616763335125858,310727142879032831580187491,2466271567593102496904482958180,257527913670269359289576293,257528208872184745869028198,11330118039871142568258698216624791912475994983,226096285172231957805476712,305892915628477941418535785,19960000754931576289883107172821869,93912854885395605492542639167587182234042422012790,379621450331966111025310586,11330085328228370215993663021981919360278375294,310731276174915340756069247,93912185781346625775195617129124176785502332955603,1355844471128484728874121544774907493526487,6302367047423808360470387480250727499210635204287146142693,1047161832409672204977451579306559488762583729416864818627330500811272056776539639345341967359]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 62224134794001194657693496349741274257532673257030096550625934394134231810213691998460905690216390877226352255708152732654783045302414905848799862334747635573566240420292186227601417197097892190951498596646482068079029906327248532222627417414585683401642716060382043173946914903981310966506575563832569533801121651436997503277802546610794864025647602960689322932582414710894450735691020814066728294764245467546179030584945310337407220947863091112193150925591555432321677612222435995500947953216255536865419658142047050930083935418676194424171113021354080955018964490753102784018116781293874442519910836739198525982341610299892410802557126541771657363345978654010188620607611284050841364135378195671997701169454115967430427118823116294256315569499639028527251976810715741734713424439991105024753124086943615527197887820259686519738347755986544623780829321278924435968833192453000271912445717018021385555112021065130355840324274336418836271340792340725370310953018415244923307328152442478951219281422643366192664173438268022074386695669559699981271245890818198966982021060343902689068829786575838229038477258062235509850020781130721498854201690915971873353865069395005837113368517843209242851535419594557456655461687395630235922570483166551822343882493468217702700226858751140839941423708466529855401453342033211423555252913528443043695458121719786239435452557835487674169451618744572265643908296646203261116684138649181790234067031076935153191682555973261062451365485581519410788534331146287823044333402675236776885427658380579397412528509904133219423459832923799998067000553928323596546993742962294223858175231169081011702094320428519863022962770052865433348462468857487192033499275485411598448352902921106023897002384730291367990648146407484272982356786931977624798087328525314454116949570844690733131900821394726335340824139635088957768055359178409860924840647638733949799008280170759098574500758605872691876660015758661900957621361971325093914220007079570295110930538917883037240925512748931500580495569181629515909773088392498295150923837036629595453172987037808206990661299204481082437358335358311974541928506857013957777022991675738609231220680671885826142759957530866339650832433580576209428819806499964790666167310612590017047703804475547947163158632940347821856576876582361490881964035451064438705730610055863997079718036316770494517229370556054771504811025798611042389319847124256771635803473848519912402856261447039040180475045413321767239806305387934433681022796437043899420313333397548408817677927524772190593355922432695029310404677677125853096156688403540373334106310746708947169231057862171990869272764292773657151296535623009162794570985730934266521028843763019622208207453871274558378968355602260935120534697955682134282334674082348681362078555707658531868883869032344286544543225695078379523120645756283298568056938833597066494909036065665565336882061451163648834567611313573040244103633480615169833240349851938458356350289341087212611189614254277592141098411632822631506462084970903468363362519994852302007190583994920346875377974618377700064)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [6302340103543347475237884234255308698427190180682641878101,281709381649680333206662230,3109858921119466405711731141719,85080734083956028926662957472991423579,11330118039870736900258375333520554983353330782,257528208872237526721670239,126291913823769722112944677404126489700,93911516579318919718895323316219719861313739861093,2080058390325826637983610346104371633106022,277154422952923298767151708064971566185,1399403276850415447863618163299890889108586,37930559319124327246956,473911613621687650901109869,20852585250740911283831352178650222,20852545593139210377481819327442031,20852545583465147201187795602648176,20852545583464556328916684593572977,1399397959938432292481581613469889222552690,1399397959938432299736021974873202329267315,304677644146914148392283252,290170534095339431124184181,275659882268902548737272950,34535655960183509003384,1399397959938313450237810216963498906627193,20852704092984092024239413599284346,20852545583464556869348639878032507,20852545568957447033973089781558396,20852585250739140396400276061695101,20852704107498877146301507627789438,20852704092984092456584977826851967,20852545578630329438502411000228992,20852704107498286490203178732498049,20852704107499762590017045686267010,20852822935229634956695226373516419,20852545590719587670677499766254724,20852545590718997230751952984747141,20852545576211887395376402888273030,20852545612475824664731179334118535,20852545568957446493541134497098888,166172485690399667443894345171471871113,1399397959938422402261222647950852786367626,31886493373687216953580001784114315,31561974820028790226796845763538060,32535530481004070407146313825266829,33184567588320923860712625866419342,37192960029468032150671,20852664483745623035304529186139280,2486073775323033812324343786641,290175845820747581702450322,11463895317718746966808493071740749039938186389,170824378374071964565299828948871818391,20203657036208627991394417781419160,35422018535405177449625,170824378374076801153751787025986890906,170826325485393916011212329814110645403,1372160081785507831076795105491464125590684,1399393307640447062203497366491154546568349,1399403941464413345157553149653508137823390,170826325485395124936923858052228459679,1399407264534402807447235409171158838684832,11463808128328422989643986059039718074818374817,170825270800092105911113482698153667746,93912765725970953930093760007289373593011983101091,32211011927345643680418142244449444,1399403276850405545552229609800328323411109,1399405935306654611748293083072688291196070,34977837320018503052456,290166991149301650295270571,422945295886103834715521091003523566153053248121236907152169675949,10973262587139491819096032550291913697477962926,37930559319124329606320,11463835420710441309549245170108507751972351153,1399393307640694649002428172571542459657395,310731423478434249487953076,11463808173528260331946507397324887366246739132,2466273990020272877568820817085,696969406425897053925368457537443566365887,19797454239743702809986264134233281,24339485793635942417332294083849411,33353282762631946123625372928350584509801661239454881753691920906159238352,3109777922941762106782305299665,295009336624980509334482132,25962752094399687247816815367072981,11463808128328422989697183517523309820623531222,32129882288931036998825717803658455,32860049034662497134087818849955032,31886493373687216953738350788226265,261214153717251727094822385100333690074,1399390640665090696984519472327524396182747,11463808128328422989697178942514573766480538844,2831152795263281822070329660661350912704005076600163009455497650757043863318998237,11463808132981370071498217320806343823850974431,1399390640665090703031510222130830045031648,11463808128328422989659702242106520264480566497,11463808128328422831223931018744819196346117346,63078620532335040611042943170918176459879676232713494290312419,422939869502975781035809286012970593460680377994509082843970940133,35421009621313155247335,34535439787402737396968,37931099981979204463850,25680894312502955257068,168167626213903181131345639724950924525,152215023827184312238058231641702214896,30830530399284500837718460707810545,170824053320702817444909843556798573826,252573928623278292400632431446867750148,4314014412441134381022313306453074273165614518013634564146618254142735,232516856266313691469568846493117888508219203958576373776072222921800339598657,51629064436225579504181614844781005154009947029943934641941983,1047160837459598083634956551509515168642528931587759014782991274113122668288675613794528407018,287758586387105632583101931,15603934670570495901734228450420796208866090572301468073251205119280890574335093157375]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 677337275215224996009390784910939798813291198022582265273633027245570893674926822214185189504351733869883672993866454880170627215147152254590424150716537972303772459086502737170623455559630188523658148743579997570982340443469163088069611184728515811226504475603257391170193631909488463723280875601956093524992056039431187073366352503209684883214494376949020726662207648522417391058732884094049991648887372921528872248587757706292322362815900239011162585486139461470605943003207163872373689592652876533968172037813076248464575916923988764704528691800193686736269235252211117929440161694682918353762110803013853511350844560646874699602393025651393607071014497705844010147515681842795281266237013218641241201557820669668281160479988191584393682940048805542355146947807417260095191755877735462741183741123090212351588833957497229303079924228798663951444430276394133180078585765292777948259041792091518847016744806186078159853348193569431856720304213818503175401369736992583321105113351591114055088732180300356064584834803770305830570106071962646120154257465976995570037173951359638445499279909501658725920334694978930839686642760711689139044861908661731906583205273653772647104306554772709263076442603731741144932456564844920401516500286658024128915848968473565644629296948879768035513646004754659215951693666103555314333882592799328119532163965027414475158937112520421801376090065258358376371189753154769089668283384844763208308819165276215338478360902576756954318295417080120693987257333574179448240646870594428566432215479240838045753390414617468433746778041070476834241970689556879596550192781995966638719665783169140479018679551569294081064140957706690257976868815973647061774100907483838121599560409255309528360853662260349721254499513369230734869796688211851243551441789486894427968967855936922452749480415664028205657605600826012219845578425369202546882025847162456480225703584928187517510440277131573659527324443114696631951449040841804950617958552324026011654958633920937562375115515632799080258180231818072534896204770490216165023060160128178493771719969837645729887368414625125658792618580984224453440404470971396005944718462698067718332564733962205876574523102131930068254534861903252200705643731568556584690197358913562335861183157264884732658871852493872985204355150437357215932634354898887384264432980159678392817058903275614159044554774831606667735219370011563534544746351979703150573860979874975317780643059165985374466796541186904499610571758680129136812529871218985629646396131623819137190153580726020228256532384957060068929423084319267582411257706052212953714962077161676404020390526302580797832865054239232336566346940303563281451599565139290965348184261099833639178808314274135003348340268198395182846258119433164507283038928305961314306691978216683220860949067490403057232202408371326905673996782188337718562634762524861602397807389056593376391817009421118688862662307707452133619953640779430074237093914950929039907749525709365584190153061255915769417720234294674992996882979900904506848755804342276776319623976076285109959754813604315460144461966747096572407763881859663856875649785816702769937761111550621780684543371892358501866561012123716190116623442620777481938036778167782758858838703596327172509422161673178712117012424639714015742164942735127504138536270054103959701868293628)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [35340406066722594472652161784374550435121315551500923976350173900349288051,769323143817802384361438005337982353716829219156045557,89893234766345910418460086647940982112835218091768,24339961217017412576773608484187898,310727143599617568053800700,3109834742898240070094595469054,162184639830034396645680959728705974016,1399390640665090700613658546881571843354370,310727143599608771960778500,769334107622655906127320623209670928235048978796261125,11463813642636118742994466113853968578514398982,310727143023148019656306440,2505880815361123995161929887500,11463808128328422989680256047075309613966569230,310730685608671301105889039,297422908529495077502529297,59463009932752312491073529793920158161027193276011818874187542,19797771156020980372297468034068248,170824784022306345574779925457511264025,2436561008569273250905637695259,85080734083975371739830841334800854812,20852595154266096137850344070197024,290161236035498588864818978,36749301304219056385827,37339579102378276826916,33797732176031713472293,31436548934596890373926,302267762221753456221335335,170825270800077598801278107148057194281,301053965723062451301035818,301058836402119036642307883,284125610047548080298372908,280504588657459513487666989,379611415068972046080716590,11463938871203257102960874894109520370893074223,20122259991862400286769258042109744,1188397414584053210594236240299875085638725681386532658,85079273245348761317871070309357367093,291380788206617160766238518,140913421747689606190331174419957952311,13381971624003563297959823989270695592199368509,170825352009011882999660635996122787647,93912007424410956538352214602998340640474085601088,301058541290275639657803586,213351479175094277214083173126054522694,2545505776506883874185662705479,2545476752989765848770157227848,2545476752989765848770157227849,11463835420709386683672190522541420334022143820,3783299521305122719464814522190,170824053736682108324764552782956474195,280504588423245939216592725,2545482806917248063697870925656,304684728399037254392524633,20852585250740911283888528933007195,1047159842995198575232569000375682291490970650290872984558309459347872797736460140728692944763,11463927977513270239244397008742275405711945604,2545505779754645857008675729286,20852545583465147201244972357005191,2545503358655929273431312838537,170824053736682108177190600193280061322,20852634768347943637906884795051923,24339961197672090489566136931364756,1206053125119124572781489065607706537168900915897285784333362276059938775955366694347797737378,164179212079604906387400686774258282408,127827129271874826078194458055078225511736725779813290667982718141601420166166748156342207,197459546353616039657781822346271913511667800023843397415042628845147705175576513713057739,11463933432666912051853834049523568802419453901,1904778086091916509409443846659507494302390453918535609009839472663748038385119217,212577753876457372554369091072688831372984565043312878008028270087492282573864664811759823121792822455037925557029714741275602938,2075240325705349699911705477580889903753759764418619592516744730892110580983017471]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 9918120371791236646800203134575139558991509912285523815490880993875469151408278554199838237043572257235417102268703328573314267398700597387395603675153859715901718440575611293515237903660238964723238179789383161519818860320330641910342480221156086784190463906320387202242698229516164838313471247669072124511282970113418270460779491619803925120871922870094960495295273985016627563857577203587381650526971758269314320747711735334634457755494023401517394422981185985739320920857877663885081062054163342933952197073215690845711698636660037706327765565810558873136977249671894076924411509216886128535793861491061063101162740077109636268229963506187729125419151778817181612881425129920304181053412219120012236952268296923766812593034564723348965440330218306481786700878858179901297817380878593068286548268389541699905250527829710631873155328649042878917606901324569377816153244786837799069947603482839820313967445828667393978342634895617976907604290397750632595621000268660939713661544909232723268902737505032552402331367653917268224506750859811397061186051285430239045646218561238327017960380041868690575087111215604590376748825261593017129974340769470206764722562569929636882898861267363394999926399521291256287706449998371563261083411390190012586966566694979971568387441740439198100798381570714172436763149458980978871183403398085435365647212047306266096313881156241681587011564602035673265580973926472956656545336300498664869070616721573474339354036704051550131477625213540047730197275153707957675209100431145918511274395194101305773970440632560066736390426079788944968490277772511985969255492862305353786108452449223151826718308981422797715726731182555862553540996621336616666657129153240130154138123662478464688383085028090873780916972143976675251611499020046802386540613294780605206400423704052881143591917130539878883222943294739057794813241358871511924592869523933509243986667362048039563432999999946214623572067047047095524495199732143362179975076424936179324732791148485557764195534112141236316361674216222035389975529748440545670402116632069689336645088710820245914378665570745468287302493923537937222154768788806821785449042382965983365336909253772311579596448569854221149704888273997703462939273560221868169130036791960663151729364177002067247060592422931603621056730371601328495186320504708886083129762387742258259565918024666570198536826935318854948450823541785479342118799193908327549298845553302185645982197622996469507987356451237741946182225380336961964086711639321401579604095178317321126186289679981239504751988994010501165103299083701963822393822171039898357722617919521942700939807055856408487648268349843450641471777014367321794596711772475983100842133593354627605599546669225374859650562658887115094933479651666187619695015597789763221881601264343472837519660786477463305711483225341011352611456009973442243171197735656813016382734627191967146694514248339726160759663936099976844390129600408527680156730415042456331065548296511456406478356479914151564751468447041565190155519815221433779511108912679455279037241584427279462659517373745902252)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [93912497991782728273691167751927730523185678823606,2545487642620598588604700700855,20852545583464556563103865216839865,43204940484966876809023267388385046721,1399403276850415449072543982976094864683204,310731275958742556494409925,20852704107498286724390359355764935,213351479175094277213506707967919960264,310727142518744861389893835,25962128094038380723412692691300557,516740059400888652685663790458155543553011681507744655817371889871,769334107622655906127239453954753818472888810161451216,310727142518744861389893842,297428516934256602317959380,422939871072427832242682377300687234549529740135450666119730213081,769330088136259627285388570344522625987339640402096347,769323143460968679789989556404683761363316629713727711,516748697477813579775039986497305522745997417359160476400308105444,71783180135056067456534819369097539814,272037975092747905303884010,11463808128328422791583249703853967466656051436,1399393307640447062203496916192766610387188,2773112635984218767575747277047,6302367049616729860626025159037766339701378486688554692860,1399403276850405545552229285541155152736509,170825595318654229180175213428855025920,20852704102662583373982002908246273,20852704107498877146517014056546563,20852803128193286449714431029424388,6302367049616239244231659919564466893448547938944123678986,11463911643960631639383982501836184424291905803,297423793991242603572080915,11463808190809279031778076151601880363953565972,1399397960506745872215604377462876671586583,2545482806917302135480701694232,93912453471986687566002882560469045453812133409061,11463922532994507088112358201494225377736274214,15416493386689754228425211498803495,22068024277871707647563658317738281,2693845784153945568554172952875,2832481768008691151386056274221,2545476756089413328304174805295,20852624869664365831185892665471281,20852634768348386612113567515160882,11463938869209415109276247234399938071408161075,20851555115361490613172171828933023,310729357443097994018173373,769328625920818780937727444323681238075282007020974531,1399406599920395007841911671159595419972038,3464762926782958635914202018492727470463124516064366708316142579397075,1047160340257837764253841731780670845529466200876285392949831111804975833286649490087133229567]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 28448029190350070078099067173612709087310128993098229120601800548372584041733906963008802958214892901858712174010567262384728259724313156776572079295733174815895475961368037670662935296665121312176622382790365094260913693420758764972075076019943104197991335901523750112098604091508701861208097976225257082621492246334232269731696004437494722296662649450107793876495400190213741226545373228010147541567893492516502207386066956943947024941451458305397755138737890409268240995015803564361486214669908865972939318695644339115089502003454011547189876300404176770048241205697394151059207302805245655192134386270742970928116574962075082970306098532279828903217645261837709463476184284619228700797623116339716586197534583772929983622557608815788262543693343841263280296431489843623319658638400854431757184457006504451781546653927133618312313004346086951495062323846929063503515676937304995740439051045815592381525337675055583907239069914820256218948385701358860275495935135251316999295741414394734347674976438742082724078129630253954847418186054223452148530008974648952107293797971503097143849868757837794963726459464719471266966593695459313180348524080274483839800007484436871012690851997285590697754900206922288252363826601191535349707875551002584206435756968900728611908662136110442473509788059756628711047908829265185451399081341696970013776562911084386125890165954653431863206953144467004503251197024868507269571003189542547310686991702436131120247353454076048722695283847827607036796558171595899801357519558083918434629699907925908006890452324696411546842627855270981653447379379108833235041110853862286198389361745174282988961848661331409530355950995463169750188914927699674094160693466580606023163975468957918001976357668694995465480753883934059574158334188851796696857660366467435420566706334387466930569790932955280827131243613996950375578605246047594419727216480899540755406902500102465275738591091657852643420522595364322861755875314900035577631777658862247047295283913514414660327807861076211241058094976302766667206597226151429103542334346106320483583906962635320682749690382778379408819008421330238337182212197654594949506652024454433803467930623412221669142114128556681324487700667381175383034088095769030153592090952418415524314673498043773545148443432632723405504898673064068342250243324820261881115987401410398402611409653364430842322171551640784840475274362283879021303550181607117433330883310281471848824509584883125020795896400675865947859765397913000014217662710241713000885984100514793779386882745916136218776411323052376208639536054889892660038664632496526356831021902782736832176248947315458416071266523178709626406408197172986775166151842046775566735962167304465255196843805902110149233835879973478764870010193475480436208564036624005049639159984324697457307895579962080079663094611215360453637710750689258671363452392688880168338420572044278575833635012302483129474194463269716545346118958825380615341290870197248990822949221002277750342467209)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [93912185781349948844937432168418119877837183693339,1399390648210830499498945141810534425309724,310729357443093595971662366,1399403276850405544343303592027315544404514,93912185781349948844937472064151605475639491998391,24015403015424706445376279420252965,493702995598376799395456966395142746832097516207888133897386373983,93912185781349949088593785983234751546272242381772,125703458542281061873077000147325643421247467008984,28383216548468600353077599872270470851248360271176007509810916504208585726,93912676512113755221230181037285095037294511404031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 19371135077925769147377145859783560989692037282998143580450517335937174726514347670720681740552613357754583599198560038302925284492834935561287185994381896436552977998378409671269153891910168506843380893330982472494555329511118496362875188601675109459453187181634156083321520623917357500189625304654516597294795874591618709906633866938536986107059089651626941128385537219475484282436043319284965202714890323985256083929472800636773216576595619452838538399475813280757940161609372223967019691580682802442407619863789191775834216437716698335906737365569782679772688120183670699336957312909501781090899067231019960224591060513915246558704823342554877236102560969857574391548000244212364391380717943595811461877821235786272836556196582077352484754317231032953123651112510738159992503137293581377986014846939492599387995043754373266044319883061711250594095958090549806887536056036832695050575318670212997079551310950392773813582311425781783782345515616898816809637875232059742212038902518140537880500409782143000730627214788803712575197327059131397706115957559151294905359615215131737400625026551862881213738269211613288009238667541656384216720152610651618782785921959489222316285806593393374599490894826800215856234802760263272136385095431902356535728945044748789970183961029661929116097975023505823690948075711157453088952556244397936713568989908200068390797630281057299047703248837050778376266464682508873536653874416107355915852371448505297685925175975895865900072996954574613316806764751339214106122058140444171834239337017352835468663708649554414819840170062384803093205798481370574558190132003751003771684180341105562443815636695411566926877885601900133434711050838970557055576735626253002492248686130273965231753677173861716765745067057069713927046737385355603779726299923222255657633854146536200241474361728302618447883871208508091601976208157553397782617416233225922124186231446587402816629944896632822696641310391146261423334415078019371166580618130944756661848124456160578956622938430320085877109462308148687832171048926887286245514652253568993688411380543678104557658959043230620634515896196601922469162577618108177294151685700849233902329501528636591344799615779104629640719221976216886977140787163018199975579721149897161662532116217737058763239174789469602108722309641416215864652509822411730275364060195396913587119629436897672868264689591784389757658686855927736756937079063965793866223184095261096537457043450381067152964844242746265367809164374618633585601997996939208116438007819342330608835741193225884700475994136671271199247084692055133120071146580532377585208755377138732549958658082658103251168535760349900540535886971253831882648226355092909363559739747990437725031178594456214896330996719717588427549023973843046090805006877374302790911503360949137130181903072)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [11463829976193138769209661248204472671301809163,85080896432356078487890469630212093148,11463889865887444927360526387746352522807129336,23042055352555133149195526585758971,11463960644619764482560926769664698330595112190,93912453493766088033549810269909862080561467110655,20852803139074651843914221336671489,459410703171459715525686533,769326068471539088519316795111230454481111138738025734,2436488466673677724692955903239,85080733776914257448889236381496030472,93912810202215507702385402423266110034773942383882,170824378374078010522887807144920888594,1399390640665090696985405168348011251905823,13471261718412845546559947063283918494025332002,25962128094038380723412692422669603,25680714168521618994469,11463944314391899931359330351339771507424900390,304685908990877877084534056,3763492480381408793662777603370,769325702917500562990548234937982902180816164169856301,93911516187266439833386442905852706796834782328110,20852545622152544262307583605880114,10385851615280202795499763614627128,23319278725499609593145,1267801728500530117955602396474,11463911643961199794433636246356919789987181887,1399390648779054887097648956478476873250113,20284846146524433545214508183237954,769333010604316410308421800112462850007545118320932168,93911516579318919637765684901613038165520976622931,93911873570928468584611806755738707003957572449620,51628721121309120405861925497374992818251782541730434287318357,769323143817780602300242698268401001081094204222780758,769327529973176419422234870006776574140129518065464663,769323143817780602301297492506514345056603652412585304,11463971533655505952591757597652136147177878874,769328260813198065667816652625744287694487263818724699,769323143817780602301784399126288581770779663048553820,93911516671887689250898155874130829899399693251934,11463938866548281542499265113689822697429579103,93911516671881706994482969674572969605228252804448,769327530151582392309648253495149696725530588849550689,422942081421414294690720179076063211888467351443568474216150775138,6302295194155258650487445867619349278147140332422119208291,422940675350625566612727415305740953026540390850251723432809903460,51628402257461566091929722241228094165082476942114776213796198,769327529794732346208894739766582930002910267977938281,11463960644619764482560926769664698330595112298,422940675350625566612727442532982848095586957923994814450649445739,769327529973176436702929249394985378611475468063257964,769326068293073237234493724809375154369016255484966253,3464754695040684456788208894423245291978755757543919246036610283648366,422941277952392163734080770764114123063867176368656394367028606319,51628573968797871549570402599732287433322104966393320423994736,51628402230519879266310026595349392387072276786266225138120051,769326068471539103141555054140320916520841691570025845,3464723423825255170102323683196360996470264372751667053890217704338809,167501308057797132470074750266858976635,422941278050570664900257051365462055380518521290205490896310285692,4278474325141597772667568862589,11463846309744316787990604240020223353792509318,11463911651272927485421173676154118196923217295,11463911643960631599762644737712827298559309202,11463944325026048445901666892540523009237595540,6670189916988954398261276810764522120929073566918176552343,93911516579320915508000322640589436284036570854809,769330818351860427246081033804942882783527816345957792,379620269830417386161747362,10385831787682522525606837301982632,258753872677985405236380825511783396597869904580701597322950568966101492381104,2931567749578026538715784066482,63078620532333944484814942999887530018881329664740353963603381,310727586555662517706831286,499305107032317927720138170,3109858921414632362676747089339,78948188172142194158605694932577832859257539179444200551298493,769330819020904570581486370654024520195492542502417855,33832327020620519869034866661995968,59463009932752312491073529793920158161026898110087842965370305,493702995598391768095494221900357496385639928974054538976061994435,20852545583464113967410659578099140,6302295194155437132684913267037820735829856108839036696008,51628500409011909986905197410336113474593505480444930241246667,11463922532995318443918837145990488137156539852,1399391313798443480098676750476681999168973,93911516579318920935839899535319945298149353895374,170824459543375241955266155995700147663,11463808176186391537501135554561912049312380368,93911516579318919475149871662742916537227078972881,422944491828480681348631899257462965964850257596868125054307579347,6302364048786173482963918138406579026691579693999621846488,336095398351193232072324569,20852545548399066353872944237688282,1350345450690151244911968732504129016870365,1399404606078361712758296945164205560444387,11463808176186391537498717702922682790962968037,3464757987456703691225724346950472606903682646072443789277961881826790,11463808176186391775221890871943363705185416679,6302364048786173482955277750429248590827340060868068947436,93911516579318920449062069047679855123413712418285,422943688359482500385323387882471131881934296772670561340414146030,93911739766444649085875909246607682823206961952241,1399409258376356863485494448945461848323573,11463808190143366890342711102989557526601020918,170825676448276925980206329001497998841,296213834991799473751569915,1399403276850405541922943105532040148563453,51628500409021411085755911015576605486429907159743393765963262,51628941800665909012323592080646183056273486472949079082972671]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1023697167596227025386719805751148124124433430856482024739801131572007307873651482665040506640936184758245226055887460261720707236483939940046461813596615435106370663858937960021869847383357087053210737640387195914078981999046343856312461093498812061490028462374519121432441886105088732031659216842935467570315790216276710663684038975899076980593991780180994079931745148242912790012036804193058847173291079193508171093864721541975938053224891838504352014828380037084914163704266907797413844264654199463066122241607494240353568521036924045723472445249796690759519757153282114225599604673047650757243697631049104247996320913194223607080534322466039485181129470642999593000420259097853277015071489720876980781878281526231059495984558459361398616609171505761176299060583229239385185323565489680471842177157628220703398596779905554744800543637685942644452754251994008311257504634225256844555624224581473869513980339051575025628303590307862950487676972828842813107195435943026679122305416797012263248768637580384335074928203651057785873166012685149051006307559056009862083049188228336016877474002364779819791344914387853780748142178096847921516018629340958071491499060444022651713384813320857980013266979841336058668467675082190948737337570703065087941557867295152811419902780101768294741396679068030552810192312443941323399608332577465376681733882178250567073976695705086347006111422979552144080504837877115276519113275096707867131559784346177657854275683942441904467552910646273040902551552416496375572690377373678545408683318494977737018890839071036714275749224541435651091063551550541905034809174286612949135328162982441466497336333673532259324210739246540436015711840986283700263299014747149744994810453072035666750919881966271567270332755819777676726501164764363901912864184697116988464155051839437220368827841168601813477043647316290002659741612282347468576316313706010834457247373084975622892566008083456029761174603667276871017967035459174744955413999263373330640209246540540170149081023243794947374550190393380604265239866456016431984707077860281702677036417577915530847886399422955688885865364970334073188334135741092201961542908981410217602110523290583643698255706162682151096462787164628648871213059624068575165066581073391175677168582176454839358288276083555793034519486681685383510091589687135206520447854224058154522066088040662445646903913821366256899023278640508314453854111063236655809956155439413778417249290214911893353360160927203883978696968213064480139381873670944533756821252224813475229056289448784583369437449217988516482025195776200797315196484577929495645085890026505419532121279469265519721436522890511552202753167280897967030499749564574909100084132296473947603440224577129789167907962800223122943959529537768109113833746191773873976641736079986390533337510377814251455229054470738861656896895355160614065440539728493017532075979994576008871257844212549056367999189845256959611719897298225333427793981501198612184052596132426634881141643324289761155335753523194660794116244832405379761273693782461498613980457085300410893040800121610062002864716227600563073468053526407043850794738400866894385119780271837108403659762497174221991730742838650524553443102567334671066426987883107158481883167054851593701771593454809158672021903357024247152279831193)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [6302361059651600215778412293885708821081293919823871260160,51628500409021411041040079761541733088285706731037243328083458,93912720999234713579892833862541380212069569050115,11463808176186391567247964271999477522132547382,422943688482156980211710859078376147336942689727624966107336455997,51628917262776861313847814156426284186795396274677946629666625,93912631834390138678476781978236036014639259596616,1399390648210860213685927489915292273358665,23041411575373391781799358620022603,34978377817952538244940,6302382007718293048666420457549365805944038944378075395917,769323144977468359268388307017349927913499500601063246,93911516579318920935839927341795234760656642029391,769323143817780591666418801342731618941010253330691920,93911516579318919475387593635103567730064233510737,51629113449144489033320100321546515311982604631903093950166866,769323145111272830459572045866564237549389669636945747,93911516579318919475466793991142542605146999666516,3464723423825426896415735042794078577233913983316900631120641113634645,422939871072439806691373901143232698571071629345565734771765458774,93911516579318919475387565828628278267553455716183,51628966287656333172440416060355310686497727904385663425754968,11463808176186391537493880818205898233699284825,769323143817780600306400456993340992080626484079671130,422944491828480681348051872961371925942667655973123363776871970651,769323143817796939841538989736031257352400497217025884,93912631910613388868836365962284108292815960160097,6302307178834461662877541743929720200834354514406836975460,1399393307640397540974262598360770261956530,769323143817780600971014454885798928460465823112148935,1399390646182609349801184034214925905049545,11463808176186391775221890871943363705185417162,51629064367370948589360026077400822023517021060040049063540713,23071097849743815923224899908505559429175521876881037381941692698128106927861508519926,322075131205466675564677184071045341788496432573149922418061157610196140898303]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 524758459380423320805082795443031771184877420190393801231531245773576908998163985683497111996975141932818317514585741033677489338682871551133569831888953641553230715322418456757350712801252879134938752915563164838301942224809771618072327145395076163978660870642589950771935745035118709851077900092639140729815506229772186372116169438061104450778246858696728126438956039982827866593373897448686069128488151210723624139316617545091967732013802346564902625013266360831052097208309159518307892095777859765066803933191357036557991820125461207812258399329239076783665700860616563439710865602015461149192856767620122326111798910227764506542027998165677442724531791870309378798497675071922571581702952796457578463339271809679673873542396206956965293931448699331276630347218154184857690238497464745623868276975155043828311027425879098946418119235625277229501404636826929895569030436038571532677686681768859303141065435020024298240886844916276330102862100774388106134832863260691776810717438100942169279145673105623817407236073194757848167028026552264131858826786333515781731013537342191804902365414780977618851351095716332409381949276019150261163611087488678128718338710855646785899020954929242018480123626694592148553653487130124610032308208822613140684500148378321249030557905807054777209872302730226812931561614310166344634875243427267715195847712965469384592928349884438299458894899011169758781834083184257953135014322727339247507923582325383036334680397576437808025247397944839927100025687178844019305873313363869719936916663686695376308031751121108659495396752280880137495650439937110299357649711558035567731196852849938599564964968846484303454489666728879272157225994282406258794070467579683740975179738247051305826242765463113469292690278431185792816405805093795854141469895920048335279203229916287968266655533550280919120644741217456118435060952512318902732697661402315027036372179788131803142674659737543665963203635625569611016615469946585060561501534356921387613140478075116944338930705221411632777691537631822530925511983029351518125024271637617835141732523686131978665679859288458209564251227294288919225942569088334030817537741051710341717977276499299421124567754305267044609699630510254793511376815821965982005387963595402896867738713776704799337459915054811937845776750797823430642700744617742174569498804107550883865168830305440133042298838046081581969092667311516029124787648918313409953177734080806436439759785749315894409722560856637019322312588571194887533424474502698280707994010576452641207619587861345433161474837015971783236251642896050008052719756052094032853631026760864303594704875380699024880763190954001096683041109395462495901706748692250102955594703598186720177334869718195461706225548041232608925319257138503993287160228709175535796657815830481210183537867822247473772695176091838196048661238486476034159375779715255649053814282194028421776189931637361158753775260025460)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [422939871072418842909256233806794291926151736317026556540420536525,93911516579318921016969537949926627009333132441831,769323143817780596983330685418176566616739362569631987,769323143817780596318716469638593373297143311154198867,3464769509202456409471890870721815147777281775252603238229712340695384,6302364050249147018487889347707425127779933950223546497412,769323143817824162431785100735562537643847029399402885,31436639010990706178439,63078620532359523573601700232227156654729519680249277241440648,51628402293379430509385407771092747078854105594870843604646281,1399397960506745872214865931206190637267338,422939871072433820015158179958968899864917866100490860384672987531,1257898210547538438770956188044,51628524928948237081534849537121945608670839659838265101302157,1644441127735943058672994666559974536591760,11463808176186391537501135554561912049312381330,6302295194155615554985372441859299572271732179283563428243,34092880057020468803988,33797732151842458155414,522274697893261446858848663,422939871072418842909256222917758550654197356403798033651058096554,6302364048786173482955277750429248590827466185852796713417,6302364048786173482963917976117591636535367191222295640562,6302364048786173482955277750468872350427239134186861148666,14319368982325035297513204336332554948207553935323712208103926431868809208043263943823188534901247]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 40063537881084703073714371646013324437523672103626586028290767822376684104456627400802234638463268275640791232606890898875022956435394369318260909387638312412774100399226545514976396505519137493846503681341438408014801600408456964966657113228389782938109344395716257211825516742229952336371023154865924487924910865842846169499410793654336354964993484857863787844241782297026507430620596669528218068323196666254043182162833728734305843350511117365931115038912521501035073791613464598005660940693943046047578399591991990056475085029343580378513421957646490155371283795690466052103764203852114300520309744236730341115346380880509141135976552780060517746322512445581798911821447568489465997888144933393537343620981717250545266627960918311528231729031716819591337414623753285597435451691307940176053959501812207999199227612030800575274997849810390407199402358002366819879334892452724192940410208435976201796663136414275850405882356547374005206516986280676614416348842985695116438717536955748203631789256124864388691135487811904117819998400672902902250399825610916358961880832314544735631558516604054809512023827587570210764915256567161439531348574187085522506246621847561786087057413628249066884736028842971388024861412143743138684513594376582124347925214261488118547128551554216090328827790642699565101278938766176276319854844303662401403643118357021396443938756504495062312017566388974012001687382103883867824964924935182723154543837572658768445117860799312320312297528766958954125285875181205043857486310901836817635932422649802032710006633927522519401788374068497073106898706709118802441284446390021824896597409340756398808680378399688489835516878755283834580329925284329677927053439405950245376390595361285911255210519260934822345933033549661250815034760285387984242758396300848019307296139924731954987530299157300905495736922224235490549829850204199176651243768548279148931488040872021714142124838373388403068792300881808224414641118657783424730020416587912024424689700798470640379149031424315358801858372016974589860189506922132247656375247118652733225297224941870009359906005785028096941767089866674346159559111067554521000610702760436001588521047901721956135118909838485442215373292392329409917183991197069722365404400694346750006278755160364405827623116156273802575037024443307080733403339974981375190476910280681053542549444869465663760060264587452792445245185866862349759162897455978442295098145635505077316735508005327144031953544771899993598783674098954798003921614365278587305263434614213695821604030799128597339800732088691505880201254194682437123055773392289850267450524375472946431841459731122732094494600976335713718866215465114794409463885561756873307132668472921526305577991503671683814412291560405976545961867022924113451759289937966829954949744811827096569523722711552546140235782055818118815921713649939954264646479774335755566219619759657894279529476784096166404)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93911516579318919475219205983285466574361530907422,11463808176186391537493880818205898234504592159,769323143817780588340427748661188348869409350577797920,93911516579318919475149871662742718337061495814945,93911516579318919475149871662742718328264865725218,64283824065553766280258173795730749761050928099891387722283811,628634369298931227981483049054511423685805557467156589876387691300,470665931796095447934605963962888974395086367531938632552161950502,64283824065553766280258173795325022283995424147291914726456103,11463808176186391537493880818205922428860676904,526613086745016453367874959731302582550490514614615365439005178665,11463808176186391537493880818205922428860676907,467374922681453035850296025597774273365313857090566783088256924460,11463808176186391537493880818205913632767654755,11463808176186391775221890871943363705185418084,422939871072433820015113567579536097148603963835958125845078260581,6302295194155258683163193317222572524732740913866042424207,118125324037899219536915689743830092801150107004271426522963479925043426368842613255174849092039654296,1222356873324922355510347542712804086971780422122130668312313853493571209182091415783045938084,51628402230519878864793156547699829914126187004002794046667746,15603927259875459537737825993487754387702535169205857580303599931274294437681531108345,3464730012472324638697576971315249406343159105169643147238982068124671]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 27894142581888650550932618883708979418681951687475018704990836708297526004568632939809480916367090762117787851400574741121160087154032192775466487369096632168719423430282590186698922845815365607398653085030600977619306951155319432775347154478612595063884908820397958201348911471909984891104657572812776185419063822098719683195932845995697964678604132326913249217386658761105034085861110033686598661348046209176267437600115964066058442724864220637530529472095617598923027194528111623466615422071427580521550170726890445736365631699261472697844420944371027907105975013515181367554816008587663911810329400584241081481298602420240292457523086050889080880938853423576180564973373835242146638574564252809888563282688769153910744918987341645588915893882308708656709833752858376294844745052175192148916907965893442965517414768017605771939941461915082726172353504455576846638295834207102431780436607964272697920270153118411888669039497231445160752461329591312483598926940593930389680034312428883068852056091153077567075637963371072571896527725878548753935068486395863069230727204092123463011417133138248145199297242309821999437934831066375100853347708191489318871520552233166586556711573131023247922934058467853312994722221852318763243859893704427559707648934686569003229721234224627892100786413488080900552039254825870759554030024195830558111732049675007891998964184950431792013266150698919442341826235941907866408013966191368976491819230685768633668615310807277233038677717221682699609236990791637324839982261786413657709792691508302256436957119117957977554369928361150850302760308431375250507013964070809045461569627227247285239023210536585030978157707487232971561602941636024816885115558349215961880530049363008792380226804937646851539752479402152596472423724165807992543360276934727621580020537710558266279859731406270989860240035333603777738015424558146988630437303020753537908134956395059005186667476436324075725336688837567641334550341907614727456488697893974120446078473390773471830405601257960056129276375962660079505878754846661821433618905910464554077694072603968497484431880671898908931441384262840618594192299702838215500657233067572851523348197696137446287460006107404755290806384494469274397081750658342861496172711231788412372674347747734535511578438208782300461609268333922274717038707411590735820190573055944769207382059983397815367384553730140830489820683466301028705545962559193088612491091212949199210706152375368287491305307026049302587444340435309782511154036140957622832016847692083613744477089735082585868129166062300564924311102995491086808369821871385821808530255405416498535356705348567663736540689455277968840015429468333997723733848614858855552289207813223579188448804030166843248908311315004368497220659728300118746535125960141202752054728010915617976972575336152650975947987685097705130172271031090852400)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1399390646101479711386577442591129447316721,11463808173528260331946509758508128801069088013,93911516579318921503747407124374383162842250395059,6302295194155258715821658288000476894112891872734245469671,51628402230519879400011037987823303008255273486708028784688635,127825732570986912023164060356628493468032558581903899486900720400113558791914757941018111]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 962163470660781620193285735904472500581506548848939956671744391186376151178641392043894526484850287534403721579732532395671433358418059664746614565641315163541798231085845666878768459427431025413367375679418054140947557453752130599703522196240121357856729305866105930779610230449010426715705880939319412371552999268367398957798630012988521065112742781599219301047628000725442006378479737233238535052172541915479099720701177287134109956143891812346603915083343340888030902964294024912700509890460005249483309228050186817319527401983256880182654100735581104433854548854871731872955801376925537109300693186409170576071835634234187292293392720805131647847359772094387326827285975450560928467873549063959364996073444654559907911918570975588780949217762451211412861594634843711070618999544898851572285604042414313652782699079214908151497006860397362122365450744114976366333990299170793908336128161363755907304309736745081165285410988658035926903516870747538873924272161559005354364632141691851862758419567402573482822019454907576213218665867681712432146379066185983996435890891795017716568776023895661806536172513755856708195500658412532986330546901547699780642852767850177133603449573909556321904557849030928425033653682074690715102470233408440279128337863859614361448973296949934103065277860642033290924835845902895444829623970414462154925368674774860365809326638843313345354779344723704608942542870107764438408886021222633083750079071275812182089699655500756518252732008625590474856729529724647691793370323804873875894173858831603269013638586316079504779890771143777089273273335351926893766172411905922429871574714815540339371323953753124435161995330755711101995780569411305647791989799080987277026090217362776986577113679275563937288715562620368794990046588553862204780751605258973802255954453369393535625973223499754078758552820740747935282615966458925461193690626966012567042655917897834407065263456557517549512312860240989731315939482621677991223070340675778256588353345827212345189115937368061232212248501103799581300905086351055186044157299972576902009579143657260434333790964844781695227986125038176266630956990329364285143146085814081926855665031841500245042592052922936365994898022671560430408467055145374544389984379368803140616159030645338760090218860250068774364954858097878023116304350280927300734818928101230858171676282709279614871246887293402421829738120020864298469906310308229093313789684064726925435852601286497968934434927729571640408891068791026892875310558716129616177694810832361730038540424977752469840146091830938451624283669328446937657304519913044323584486140615804685353291705101803018015899222904353288448794755683093567282247106424855457682560145266665947449824794817880503026447576183999494758311230650276297959631989272522922649361139705939731300905921542473309060905105157298)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1399390646507127873229233498316149686713896]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 41 s23 15872 (Replay.Compact.unpack 41 15872 297314585796805091844700051085734908805889538046063820839897898598702573499550150316936397842600829174394296945413534313985043220557034130965330615894240352415650060242790070892014296796841194045584625840749146591993752)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611306514797607616402730660659566349816353507671801856 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 15912
  rw [show get s24 15912 = 231584178528552284187732611306514797607616402730660659566349816353507671801856 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit3 : assign z 56 = false := by
    have eq : assign z 56 = true ↔ Seen z 55 0 := cell (x:=55) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 96 = false := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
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
  have bit8 : assign z 60 = false := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 26 = false := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (231584178528552284187732611306514797607616402730660659566349816353507671801856 : Nat).testBit i → i=29 ∨ i=52 ∨ i=65 ∨ i=112 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611306514797607616402730660659566349816353507671801856 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611306514797607616402730660659566349816353507671801856 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611306514797607616402730660659566349816353507671801856 : Nat).testBit i.val → i.val=29 ∨ i.val=52 ∨ i.val=65 ∨ i.val=112 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
