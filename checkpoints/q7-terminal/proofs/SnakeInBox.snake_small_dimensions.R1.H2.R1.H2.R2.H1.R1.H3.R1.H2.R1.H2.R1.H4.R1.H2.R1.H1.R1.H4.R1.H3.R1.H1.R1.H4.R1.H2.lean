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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))))) (.fork (.fork (.fork (leaf 20342374440963) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (.fork (leaf 108312969388163) (leaf 39033669476355)) (.fork (leaf 39034206347267) (leaf 109410601984131))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 1122313) (.fork (leaf 22541666230281) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 110512261243017))))) (.fork (.fork (.fork (leaf 6198790635083801870468) (.fork (leaf 41232692764675) (leaf 111609893707907))) (.fork (.fork (leaf 111610027925635) (leaf 111610833232003)) (.fork (leaf 111611906973827) (leaf 1155085)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 112711552868493)) (.fork (leaf 112711552835717) (leaf 7526974222789667537028))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046286980775231620) (.fork (leaf 1171471) (leaf 25840603766799))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938927759) (leaf 7600842263877932630150)))) (.fork (.fork (leaf 7600842271574514024582) (.fork (leaf 26939175837705) (leaf 82208726765350394861289480))) (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 6493974569610265067656) (leaf 7674566190327676371080))))) (.fork (.fork (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 7674638256168252833928))) (.fork (.fork (leaf 14844816416771) (leaf 28038955950083)) (.fork (leaf 14844950634499) (leaf 83023128322179)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 116008477155459) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 7748434236364146507923)) (.fork (leaf 1220629) (leaf 29138736029715))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 29139004465171) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 99516071190675) (leaf 117108257235091))) (.fork (.fork (leaf 117110136283283) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436))) (.fork (.fork (leaf 7822230220957683957892) (leaf 1237015)) (.fork (leaf 84023517546408279781031942) (leaf 100615582834835)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 118209782161559))) (.fork (.fork (leaf 100615985488019) (leaf 118208171532435)) (.fork (leaf 118209782145171) (leaf 118209782210711))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969714099905612644488) (leaf 7969822190145161576596)))) (.fork (.fork (leaf 7969822186296669536392) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))) (.fork (.fork (leaf 1269787) (leaf 32437673631771)) (.fork (leaf 32437539397651) (leaf 50031738724379))))) (.fork (.fork (.fork (leaf 32437673615379) (.fork (leaf 50031738740763) (leaf 102815008776339))) (.fork (.fork (leaf 120407194820755) (leaf 120409073901723)) (.fork (leaf 8043618171440365453450) (leaf 18143888236565)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 85835946946058649289785356) (leaf 85837127663781805736280084))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 1302559)) (.fork (leaf 52228882915351) (leaf 86441664369572614550798350))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 88521357582479) (.fork (leaf 122608365609119) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122606218043535) (leaf 122608365592727)))) (.fork (.fork (leaf 7010483411371519295630) (.fork (leaf 8191075032088930599054) (leaf 8191210140627843104918))) (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 8191210140077751713934) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749213) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (.fork (leaf 18143888220177) (leaf 35736342732825)) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 88521357598865) (.fork (leaf 123705863954585) (leaf 123705863954577))) (.fork (.fork (leaf 123705863905425) (leaf 23641983311875)) (.fork (leaf 91820295217283) (leaf 94019318472835))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 94019452690563) (.fork (leaf 98417499201667) (leaf 124805778268291))) (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717)))) (.fork (.fork (leaf 29139809902627) (.fork (leaf 29140078338083) (leaf 55528894275619))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (.fork (leaf 55528894275589) (leaf 95119098552483)) (.fork (leaf 99517145063587) (leaf 125905424130211)))) (.fork (.fork (leaf 99517413499043) (.fork (leaf 125905692565667) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (leaf 99517145063557))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))) (.fork (leaf 125906229502117) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412490009117514285188) (leaf 1368103))) (.fork (.fork (leaf 96218610196643) (leaf 100616656707747)) (.fork (leaf 127004935774371) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 127005338443943) (.fork (leaf 127005875314855) (leaf 100617059360931))) (.fork (.fork (leaf 127005875298467) (leaf 127005875364007)) (.fork (leaf 8486285992611741450374) (leaf 1384489)))) (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 101716168335525))) (.fork (.fork (leaf 92919941079177) (leaf 128105521160359)) (.fork (leaf 128104447402121) (leaf 6789194545579406164104))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8560118009301034123428) (.fork (leaf 8560081976655523119240) (leaf 8560118005452542083208))) (.fork (leaf 8560118009301034123400) (.fork (leaf 8560118009301034107016) (leaf 1400875)))) (.fork (.fork (leaf 32438747504683) (.fork (leaf 32438613270563) (leaf 58827831877675))) (.fork (.fork (leaf 32438747488291) (leaf 58827831894059)) (.fork (leaf 90068884478223274941366282) (leaf 96218878664867))))) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (.fork (leaf 102816082649251) (leaf 129205167055019)) (.fork (leaf 129205167022243) (leaf 8633859947400709554314)))) (.fork (.fork (leaf 8633913991695749628042) (.fork (leaf 1417261) (leaf 26941055131685))) (.fork (.fork (leaf 59926672416811) (leaf 59926403964965)) (.fork (leaf 33538393350181) (leaf 59926672416805))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307602444))) (.fork (leaf 130304007577771) (.fork (leaf 103915460059301) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812916909) (.fork (leaf 103915460010125) (leaf 8707709976289488486564))) (.fork (.fork (leaf 8707655931444491223180) (leaf 8707709976289488486540)) (.fork (leaf 8707709976289488437388) (leaf 1433647))))) (.fork (.fork (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122137102) (leaf 97318524510375))) (.fork (.fork (leaf 131403519221931) (leaf 131403384971431)) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (leaf 8781505959783715651726) (.fork (leaf 8781505959783715618958) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 35737416622121) (leaf 35737416622097))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35737416605737) (.fork (leaf 26941055115281) (leaf 35737416605713))) (.fork (leaf 35737416572945) (.fork (leaf 97318524526761) (leaf 97318524526737)))) (.fork (.fork (leaf 132503030849709) (.fork (leaf 97318524493969) (leaf 132503030849705))) (.fork (.fork (leaf 132503030849681) (leaf 97318390276241)) (.fork (leaf 132503030833321) (leaf 132503030800529))))) (.fork (.fork (.fork (leaf 8855301943827497320616) (.fork (leaf 8855301943827497320592) (leaf 1466419))) (.fork (.fork (leaf 63225878454323) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 63225878437923)))) (.fork (.fork (leaf 63225878437907) (.fork (leaf 133602945179827) (leaf 133603213615283))) (.fork (.fork (leaf 133602810945699) (leaf 133602810945683)) (.fork (leaf 133603213631667) (leaf 133602945163427))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133602945163411) (.fork (leaf 133603213598883) (leaf 1482805))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 103916265447589))) (.fork (.fork (leaf 103916265447573) (leaf 101716973625493)) (.fork (leaf 103915996881045) (leaf 6936804533563976614036))))) (.fork (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028))) (.fork (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (leaf 105015642841255)))) (.fork (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 135801968320663))) (.fork (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577))) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 101717107974313) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (leaf 101716973658265))))) (.fork (.fork (.fork (leaf 136901614280873) (.fork (leaf 136901614280857) (leaf 136901614182553))) (.fork (.fork (leaf 9150449853405299277976) (leaf 1531963)) (.fork (leaf 94905178124558541550665770) (leaf 94905178124558541550665754)))) (.fork (.fork (leaf 103916399583387) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224227823600260169882) (leaf 1548349))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738222026805) (.fork (leaf 35738222026797) (leaf 68723839311931))) (.fork (leaf 33539064504365) (.fork (leaf 33539064504349) (leaf 68723570860085)))) (.fork (.fork (leaf 33539064438813) (.fork (leaf 68723570860077) (leaf 35738221977645))) (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 68723839311901) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (.fork (leaf 68723570810909) (leaf 68723570745373)) (.fork (leaf 103916399665325) (leaf 139100906021045)))) (.fork (.fork (leaf 139100906021037) (.fork (leaf 139100905971885) (leaf 9298023808194401697948))) (.fork (.fork (leaf 9298023808194401632412) (leaf 9298023808193998979228)) (.fork (leaf 1564735) (leaf 35738356244527))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 35738356244511) (.fork (leaf 69823350956091) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 69823216705583)))) (.fork (.fork (leaf 69823216705567) (.fork (leaf 105015911309487) (leaf 105015911309471))) (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866527) (leaf 105015642808479))))) (.fork (.fork (.fork (leaf 140200551833759) (.fork (leaf 140200551768223) (leaf 96716463925156082222497824))) (.fork (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696)) (.fork (leaf 96718788228421268288176160) (leaf 96718788228420168508112928)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)) (.fork (leaf 125907840344261) (leaf 125908377215173))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 125907571875973) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (leaf 7822338331541218279556) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 807167736395659413314345648134) (.fork (leaf 14430052551) (leaf 15503794375))) (.fork (.fork (leaf 13490512007) (leaf 15503909063)) (.fork (leaf 69521130762156212991049862) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 44535120453641) (.fork (leaf 114912455614661) (leaf 119310502125765))) (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107668906183) (leaf 119310502125705)))) (.fork (.fork (leaf 128106595147913) (.fork (leaf 8560262142083443753096) (leaf 74))) (.fork (.fork (leaf 202) (leaf 817072465783336024931681452042)) (.fork (leaf 14698520779) (leaf 15772262603))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 13758980235) (.fork (leaf 15772377291) (leaf 14698504331))) (.fork (leaf 15772246155) (.fork (leaf 70730204155725631133859978) (leaf 44535388921869)))) (.fork (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 114912724082885))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))))) (.fork (.fork (.fork (leaf 130306960629963) (.fork (leaf 130305886871693) (leaf 52232104534087))) (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 123709085556937)))) (.fork (.fork (leaf 132506252353741) (.fork (leaf 123709085556881) (leaf 132505178579089))) (.fork (.fork (leaf 132506252353737) (leaf 123709085524113)) (.fork (leaf 132505178546321) (leaf 132506252353681))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 133605361377491) (.fork (leaf 133605092909203) (leaf 133605361344659)))) (.fork (.fork (leaf 8043744303020015894674) (.fork (leaf 102762974726246480931749908) (leaf 117112149942421))) (.fork (.fork (leaf 119311307415701) (leaf 121510330671253)) (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540))))) (.fork (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002018649834291348))) (.fork (.fork (leaf 52232641372183) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 118211661586583) (leaf 9076798002144061571222))) (.fork (.fork (leaf 1777753) (leaf 123709622509781)) (.fork (leaf 136903762043093) (leaf 119311441764505))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 52232909840411))) (.fork (.fork (leaf 122610245001371) (leaf 9224371956933029675162)) (.fork (leaf 1810525) (leaf 68725718605853)))) (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 123709890928845)) (.fork (leaf 139103322218709) (leaf 139103322218701))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825364451359) (leaf 69825364418591))) (.fork (leaf 105784551419033653416149022) (.fork (leaf 123710025195735) (leaf 123710025195679)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 122610245099679))) (.fork (.fork (leaf 140202699612319) (leaf 1843297)) (.fork (leaf 141302345490641) (leaf 141302345490593))))) (.fork (.fork (.fork (leaf 141302345474265) (.fork (leaf 141302345474257) (leaf 141302345474209))) (.fork (.fork (leaf 141302345441489) (leaf 141302345441441)) (.fork (leaf 141302345375905) (leaf 8302034753247350751392)))) (.fork (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387))) (.fork (.fork (leaf 8634112179769926238370) (leaf 1876069)) (.fork (leaf 107598678076773038304280612) (leaf 107598678076771388835266596))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 128108474425541) (.fork (leaf 130307497681093) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 61029808136231) (leaf 128108608643271)) (.fork (leaf 131407277777095) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 132506789404901)))) (.fork (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 132506789404841))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 132506789159081)))) (.fork (.fork (leaf 136904835670185) (.fork (leaf 9150666052579048063144) (leaf 8855486620552901755048))) (.fork (.fork (leaf 9150666052578913616040) (leaf 1925227)) (.fork (leaf 61030211084363) (leaf 59930564976683))))) (.fork (.fork (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 130307900137643))) (.fork (.fork (leaf 131407411962059) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 129207851638955)))) (.fork (.fork (leaf 138004481532075) (.fork (leaf 9224444023324234498218) (leaf 1941613))) (.fork (.fork (leaf 68726792478821) (leaf 68726792478765)) (.fork (leaf 68726792429645) (leaf 68726792429613))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016382146554406048989228) (leaf 132507057873125))) (.fork (leaf 139104396091627) (.fork (leaf 132507057873069) (leaf 139104127639781)))) (.fork (.fork (leaf 130307900350637) (.fork (leaf 132507057823949) (leaf 132507057823917))) (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298240007367613317292))) (.fork (.fork (leaf 1957999) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422)))) (.fork (.fork (leaf 132507192090799) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (.fork (leaf 9372026984762366017742) (leaf 8855513644349823500462)) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 141303419363565) (.fork (leaf 141303419347177) (leaf 141303419347153))) (.fork (leaf 141303419347121) (.fork (leaf 8892402629997261095088) (leaf 114)))) (.fork (.fork (leaf 242) (.fork (leaf 7986913395) (leaf 8255348851))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896947) (leaf 8255332435))))) (.fork (.fork (.fork (leaf 8255332403) (.fork (leaf 7718330419) (leaf 7718199347))) (.fork (.fork (leaf 16577896691) (leaf 16846332147)) (.fork (leaf 16443662563) (leaf 16443662547)))) (.fork (.fork (leaf 16443662515) (.fork (leaf 16846348531) (leaf 16577880291))) (.fork (.fork (leaf 16577880275) (leaf 16577880243)) (.fork (leaf 16846315747) (leaf 16846315731))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16846315699) (.fork (leaf 16309313747) (leaf 16309313715))) (.fork (leaf 75566940623010503428030642) (.fork (leaf 68727329415269) (leaf 68727329415253)))) (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (.fork (leaf 64329148440629) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))))) (.fork (.fork (.fork (leaf 139104664576229) (.fork (leaf 139104664576181) (leaf 134706483732693))) (.fork (.fork (leaf 134706483732661) (leaf 134706483601589)) (.fork (leaf 9298276040562678857908) (leaf 2023543)))) (.fork (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407))) (.fork (.fork (leaf 136905775538391) (leaf 136905775538359)) (.fork (leaf 140204310421735) (leaf 140204310421719))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204310421687) (.fork (leaf 135805995376823) (leaf 135805995245751))) (.fork (leaf 141303956185273) (.fork (leaf 9187586568371679461560) (leaf 69827377979507)))) (.fork (.fork (leaf 68727732068459) (.fork (leaf 68727732068443) (leaf 68727732068411))) (.fork (.fork (leaf 69827243696187) (leaf 139105067229403)) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 141304224653501) (leaf 9335178535360133824700)) (.fork (leaf 2089087) (leaf 115457138711704186634747966))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (leaf 141304358985919) (.fork (leaf 141304358953151) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023841345) (leaf 141304359002337))) (.fork (.fork (leaf 141304358969585) (leaf 141304358969569)) (.fork (leaf 141304358904033) (leaf 141304224751841))))) (.fork (.fork (.fork (leaf 141304224686305) (.fork (leaf 141303956250849) (leaf 9482770506747171700928))) (.fork (.fork (leaf 3162371) (leaf 3187075)) (.fork (leaf 3195139) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3482023)) (.fork (leaf 3514795) (leaf 3547567))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3383707) (.fork (leaf 3244303) (leaf 3326223))) (.fork (leaf 3457297) (.fork (leaf 3227927) (leaf 3408153)))) (.fork (.fork (leaf 3424537) (.fork (leaf 3490073) (leaf 3375389))) (.fork (.fork (leaf 3490077) (leaf 3522845)) (.fork (leaf 3359007) (leaf 3424553))))) (.fork (.fork (.fork (leaf 3326251) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3457325) (leaf 3359023)) (.fork (leaf 3375413) (leaf 3391797)))) (.fork (.fork (leaf 3424565) (.fork (leaf 3506485) (leaf 3359035))) (.fork (.fork (leaf 3391803) (leaf 3522875)) (.fork (leaf 3350935) (leaf 3375425))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408193) (.fork (leaf 3440961) (leaf 3473729))) (.fork (leaf 3522881) (.fork (leaf 3342661) (leaf 3211591)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3293515))) (.fork (.fork (leaf 3342667) (leaf 3424597)) (.fork (leaf 3211615) (leaf 3244383))))) (.fork (.fork (.fork (leaf 3318163) (.fork (leaf 3424613) (leaf 3178861))) (.fork (.fork (leaf 3309933) (leaf 3211631)) (.fork (leaf 3342703) (leaf 3482023)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3449251) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (leaf 3441021))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 10201653272))) (.fork (.fork (leaf 10604306462) (leaf 11275395112)) (.fork (leaf 11543830572) (leaf 11678048302))))) (.fork (.fork (.fork (leaf 15301927012) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (.fork (leaf 16643981319) (leaf 16644104312)) (.fork (leaf 17046757502) (leaf 10201686040)))) (.fork (.fork (leaf 10604339230) (.fork (leaf 11543863340) (leaf 11678081070))) (.fork (.fork (leaf 15301959780) (leaf 16107044875)) (.fork (leaf 16107266160) (leaf 16643981323))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 83572547584016) (leaf 86871082516496))) (.fork (leaf 95667175669776) (.fork (leaf 131951059927056) (leaf 136349106503696)))) (.fork (.fork (leaf 139647641436176) (.fork (leaf 86871619387416) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 102264782405656)) (.fork (leaf 131951596797976) (leaf 136349643374616))))) (.fork (.fork (.fork (leaf 139648178307096) (.fork (leaf 92369580261406) (leaf 95668115193886))) (.fork (.fork (leaf 102265185058846) (leaf 131951999451166)) (.fork (leaf 136350046027806) (leaf 139648580960286)))) (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 102265856147496))) (.fork (.fork (leaf 116559507521576) (leaf 125355600674856)) (.fork (leaf 131952670539816) (leaf 136350717116456))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 139649252048936) (.fork (leaf 95669054717996) (leaf 125355869110316))) (.fork (leaf 131952938975276) (.fork (leaf 136350985551916) (leaf 102266258800686)))) (.fork (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 139649654702126))) (.fork (.fork (leaf 131953878499386) (leaf 136351925076026)) (.fork (leaf 139650460008506) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16644694136))) (.fork (.fork (leaf 125358553464916) (leaf 131955623329876)) (.fork (leaf 136353669906516) (leaf 139652204838996)))) (.fork (.fork (leaf 131956697071716) (.fork (leaf 136354743648356) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 5] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 17] (by decide)),⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.sepC 3 (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 1 [1, 7, 35] (by decide)),⟨(m.upC 3 1 [1, 11, 19] (by decide)),(m.upC 3 1 [1, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 19] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩,⟨(m.upC 3 1 [7, 19, 35] (by decide)),(m.upC 3 1 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)),⟨(m.upC 4 0 [6, 0, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩,⟨⟨(m.upC 5 0 [7, 1, 21] (by decide)),⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 1, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)),(m.upC 5 1 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)),⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩,⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.upC 7 0 [5, 3, 23] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 24] (by decide))⟩,⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),⟨(m.upC 8 1 [9, 0, 40] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩,⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 42] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),(m.upC 10 1 [8, 14, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 28] (by decide))⟩,⟨(m.upC 12 0 [13, 8, 28] (by decide)),(m.upC 12 0 [13, 28, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 28] (by decide)),⟨(m.upC 12 0 [14, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 44] (by decide)),(m.upC 12 1 [14, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 8, 4, 28, 44] (by decide)),(m.upC 13 0 [12, 15, 9] (by decide))⟩⟩⟩,⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)),⟨(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.upC 14 0 [12, 10, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.upC 14 1 [15, 10, 6] (by decide)),⟨(m.upC 14 1 [15, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 6] (by decide))⟩⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),⟨(m.lowC 14 1 [15, 12, 10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide)),(m.sepC 15 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [14, 13, 31] (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 7, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 7] (by decide)),⟨(m.upC 15 1 [14, 11, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 1 [18, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 24, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 49] (by decide)),(m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [25, 1, 49] (by decide)),(m.upC 17 1 [16, 19, 21] (by decide))⟩,⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 21, 25] (by decide)),⟨(m.upC 17 1 [16, 21, 49] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 1] (by decide))⟩,⟨(m.upC 17 1 [19, 21, 49] (by decide)),(m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)),⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [21, 25, 1] (by decide))⟩⟩,⟨(m.upC 17 1 [21, 25, 49] (by decide)),⟨(m.upC 17 1 [21, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.sepC 18 (by decide))⟩⟩,⟨⟨(m.upC 18 1 [19, 16, 22] (by decide)),(m.upC 18 1 [19, 16, 26] (by decide))⟩,⟨(m.upC 18 1 [19, 16, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [19, 26, 50] (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.upC 19 1 [18, 17, 27] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)),(m.upC 19 1 [18, 27, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩,⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)),⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨(m.upC 20 0 [21, 22, 28] (by decide)),⟨(m.upC 20 0 [21, 16, 28] (by decide)),(m.upC 20 0 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 0 [22, 16, 28] (by decide)),(m.upC 20 0 [22, 28, 52] (by decide))⟩,⟨(m.lowC 20 0 [21, 22, 16, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 23, 17] (by decide))⟩⟩,⟨⟨(m.upC 21 0 [20, 23, 53] (by decide)),(m.upC 21 0 [20, 17, 53] (by decide))⟩,⟨(m.upC 21 0 [23, 17, 29] (by decide)),(m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),⟨(m.upC 21 1 [20, 17, 29] (by decide)),(m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 29, 53] (by decide)),⟨(m.upC 21 1 [17, 29, 5] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩,⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)),⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [23, 20, 54] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 31, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)),⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 31, 7] (by decide))⟩⟩,⟨(m.upC 23 0 [19, 31, 7] (by decide)),⟨(m.upC 23 1 [22, 21, 19] (by decide)),(m.upC 23 1 [22, 21, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 21, 55] (by decide)),⟨(m.upC 23 1 [22, 19, 7] (by decide)),(m.upC 23 1 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 1 [21, 19, 55] (by decide)),(m.upC 23 1 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 31, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 28, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 0 [28, 16, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 0 [28, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),(m.upC 24 1 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 29, 17] (by decide))⟩⟩,⟨⟨(m.upC 25 1 [27, 29, 9] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.upC 25 1 [29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),(m.upC 26 1 [24, 30, 18] (by decide))⟩⟩⟩,⟨⟨(m.upC 26 1 [30, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 58] (by decide)),(m.upC 26 1 [18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩,⟨(m.upC 27 0 [25, 31, 19] (by decide)),⟨(m.upC 27 0 [25, 31, 11] (by decide)),(m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 19] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩⟩,⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩,⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.upC 28 1 [29, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.sepC 29 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 29 0 [28, 31, 25] (by decide)),⟨(m.upC 29 0 [28, 31, 21] (by decide)),(m.upC 29 0 [28, 31, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [28, 25, 21] (by decide)),⟨(m.upC 29 0 [28, 25, 13] (by decide)),(m.upC 29 0 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [28, 21, 13] (by decide)),⟨(m.upC 29 0 [28, 21, 61] (by decide)),(m.upC 29 0 [31, 25, 21] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 13] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),(m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 0 [31, 13, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩,⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 1 [28, 21, 61] (by decide)),⟨(m.upC 29 1 [25, 21, 61] (by decide)),(m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))⟩⟩,⟨⟨(m.lowC 29 1 [28, 31, 21, 13, 61] (by decide)),(m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))⟩,⟨(m.sepC 30 (by decide)),(m.upC 30 0 [31, 28, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 30 0 [31, 28, 14] (by decide)),⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),⟨(m.upC 30 0 [31, 14, 62] (by decide)),(m.upC 30 0 [28, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [28, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),⟨(m.upC 30 1 [22, 14, 62] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 39, 3] (by decide)),⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩,⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 36 1 [37, 4] (by decide)),⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [52, 4] (by decide)),⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 33, 5] (by decide)),⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 54] (by decide)),⟨(m.upC 38 0 [36, 34, 6] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 7] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 55, 7] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 44, 56] (by decide)),⟨(m.upC 40 1 [42, 56, 8] (by decide)),(m.upC 40 1 [44, 56, 8] (by decide))⟩⟩⟩,⟨⟨(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide)),⟨(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 1 [43, 33, 9] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [46, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩,⟨⟨(m.sepC 43 (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.upC 44 0 [46, 36, 12] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩,⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩⟩,⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),⟨(m.upC 46 1 [47, 44, 42] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)),⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [44, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 1 [46, 39, 63] (by decide)),(m.upC 47 1 [46, 63, 15] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 47 1 [45, 43, 63] (by decide)),⟨(m.upC 47 1 [45, 39, 63] (by decide)),(m.upC 47 1 [45, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)),(m.upC 47 1 [43, 63, 15] (by decide))⟩,⟨(m.upC 47 1 [39, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩,⟨⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)),⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [54, 34, 18] (by decide)),(m.upC 50 1 [51, 48, 34] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [49, 59, 19] (by decide)),(m.upC 51 1 [49, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.upC 51 1 [55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩,⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [60, 36, 20] (by decide)),⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 49, 61] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.lowC 53 0 [52, 55, 49, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨(m.upC 53 1 [52, 55, 61] (by decide)),⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 21] (by decide)),⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))⟩⟩,⟨⟨(m.sepC 54 (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)),(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 55 1 [54, 53, 63] (by decide)),⟨(m.upC 55 1 [53, 51, 63] (by decide)),(m.upC 55 1 [53, 63, 39] (by decide))⟩⟩,⟨(m.upC 55 1 [53, 63, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.pinC 56 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 56 1 (by decide)),⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),(m.upC 56 1 [57, 60] (by decide))⟩,⟨(m.upC 56 1 [57, 48] (by decide)),(m.upC 56 1 [57, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 24] (by decide)),⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩,⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 1 [60, 24] (by decide)),⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),⟨(m.upC 57 1 [56, 61, 25] (by decide)),(m.upC 57 1 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 25] (by decide)),(m.upC 57 1 [56, 41, 25] (by decide))⟩,⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩,⟨(m.upC 59 1 [63, 51, 27] (by decide)),⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [61, 56, 52] (by decide)),⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.upC 61 1 [63, 53, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩,⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.upC 62 1 [63, 60, 30] (by decide)),⟨(m.upC 62 1 [63, 58, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.sepC 63 (by decide)),⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 1 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 1 [62, 59, 55] (by decide)),(m.upC 63 1 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 1 [62, 55, 47] (by decide)),(m.upC 63 1 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 1 [61, 55, 47] (by decide)),⟨(m.upC 63 1 [59, 55, 47] (by decide)),(m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))⟩⟩,⟨⟨(m.bitC 0 0 (by decide)),(m.conC 0 (by decide))⟩,⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.conC 10 (by decide)),(m.conC 11 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.conC 6 (by decide)),⟨(m.bitC 6 2 (by decide)),(m.bitC 6 5 (by decide))⟩⟩,⟨(m.bitC 7 3 (by decide)),⟨(m.bitC 10 2 (by decide)),(m.bitC 11 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 2 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 13 0 (by decide))⟩⟩,⟨⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 19 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 20 5 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 3 (by decide)),(m.bitC 22 0 (by decide))⟩,⟨(m.bitC 25 0 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 4 (by decide)),(m.bitC 28 0 (by decide))⟩⟩,⟨⟨(m.bitC 28 1 (by decide)),(m.bitC 28 5 (by decide))⟩,⟨(m.conC 5 (by decide)),(m.bitC 31 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 31 1 (by decide)),⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩⟩,⟨(m.bitC 31 5 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 4 (by decide))⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 46 1 (by decide)),(m.bitC 46 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 4 (by decide)),⟨(m.bitC 49 2 (by decide)),(m.bitC 53 0 (by decide))⟩⟩,⟨⟨(m.bitC 53 4 (by decide)),(m.bitC 54 1 (by decide))⟩,⟨(m.bitC 54 5 (by decide)),(m.conC 9 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.conC 8 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩,⟨(m.pairC 2 1 21 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 49 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 1 21 0 (by decide)),(m.pairC 4 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩,⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 14 0 (by decide))⟩⟩,⟨(m.pairC 7 0 22 0 (by decide)),⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 62 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 22 0 (by decide)),(m.pairC 11 0 28 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),(m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 28 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩,⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 21 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 28 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩,⟨(m.pairC 19 0 55 0 (by decide)),(m.pairC 19 0 59 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 21 0 22 0 (by decide)),(m.pairC 21 0 49 0 (by decide))⟩⟩,⟨(m.pairC 21 0 55 0 (by decide)),⟨(m.pairC 21 0 59 0 (by decide)),(m.pairC 22 0 28 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 28 0 55 0 (by decide)),(m.pairC 28 0 59 0 (by decide))⟩,⟨(m.pairC 28 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩,⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,81369497767946,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,362878838411281,433247582588946,433251877556243,59379265671189,112155823804438,59379802542103,332092513292312,340888606314521,464033908625434,340889143185435,464034445496348,94567933251613,367281180872734,376077273894943,376077810765856,393669996810273,499223113076770,499224186818595,57720213541,62015180838,53959954471,62015639592,230917039886378,178140479787051,459649822396460,477242008440877,512426380529710,442056560644143,512430675628080,477242006474801,512426378563634,398961164933269543421546548,58794086453,63089053750,55033827383,63089512504,63086891065,34536232497912903700539,178141553659964,169343313154109,239718501879870,459650896138303,521224621297728,459650894303297,486039175204930,521223547293763,521227842523204,521223545458757,25503961159,29798928457,21206896715,32174977212080062009420,208930563919949,477245766996046,490440443531343,543217001664592,477245765029969,472846644777042,208932176760915,204533591281748,208931637792853,490440978436182,34536448719079703908439,244119770468440,244119231500377,512434434576474,525629111111771,543221297156188,512434432610397,525628574109790,543222907768927,525628572143712,244120844341345,239722258862178,244120305373283,525630184984676,521231599505509,525629647851622,552019000922215,525629646016616,516831405510761,552017925083242,31947657323,33021399148,33020285040,33019236465,26576785522,22281818227,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,60940718209,302267762492004626020765826,274909317206147,274909316681860,274909315633285,257312835670150,257312834621575,257308539654280,547622564827273,547622564302986,547622563254411,556418657849484,556418656276621,538822176313486,538822175264911,538817880297616,279307900129425,560817778692242,547623101239444,547623100190869,560817239724184,543220758712473,543216463745178,279309511921819,274910928015516,274910927491229,274910926442654,279308972953759,556420268134560,556420267085985,560818315169954,560818314645667,560818313597092,552017925607589,552013630640294,35421892403824187412649,295012731564574974149791915,25962752021863400147132925538177196,251482546378130106297258159,311907879299243541086212273,23909610725211147210930,4026765492,6174249141,36780085431,38390698169,40538181819,44833149117,4026896575,37853958337,38390829251,41612054725,45907022023,129756600832200,116561923903689,116561923379402,129756063437003,129756062912716,402469848453325,411265941475534,398071264547023,398071264022736,411266478346449,402469311058130,402469310533843,411265404080340,391704363136410020340699349,31289353326164871090390,33945864629959086248152,472847183614169,481643276636378,468448598135003,481643813507292,472846644646109,481642737668318,508035851194591,516831944216800,503637265715425,2357267556681259372349974155490,110874169571,37635807919851809476838,257527913381994995692802282,111947714795,111947911407,110876397808,139587144321126226558567657786004550357399794487538,20203726429766389912307142815322360,295012141304800008190693625,114094936314,4209126706414113260082641113339,461828554846805744978694400,461828554846755158853521666,2476177510334555939557612818691,494455678061052546466844933,2297839181240535331792960917766,295012731600610359648588040,2060145022143449308805405741322,2476152119350389026202514690315,2476152119350389026210031046924,2139382855178826834701491671309,2476177510334592010144664064270,113021456655,116241895696,116243075345,301056917940763964056211731,2416744296976998214624686018837,2060145021258005580073207730454,291385511383846930658562328,36750364204313750999322,461828554846805749273661724,295010370147117758516138270,278084965896596592349352224,31288614639056880046370,85080896343200216257398988732896514343,2416750342639168027681126224169,102284235050,297423793991242605182685484,28042366043830084112686,229723062631056051436032303,301057360662582140735721779,102284431668,3773395991840173693419877044533,696981374102783336584288512231770890441014,15416443854579744614076152982016311,2466273990020326973536880857401,696979375635865440794415236090395668844860,83086161844304760700203810415336296767,478750269027835068952154432,3819501137640591682,295004909280271238586569029,2198811231504886504404969623879,113022505288,27747218134252147839306,470277161668759962972721484,3119739471842978618173023195471,2416744297419774144189433155920,27009186215327559356753,301056475002715806500065622,3050424501049752422387882791255,111950074200,102284038489,3773381483992414502928971338074,37634727005355653271901,284125610047548079492993375,295012731672674566863458656,2357267556681259363553881133409,1881880445346907620353327534434,2515715411848028972333639930214,2377066125382031045289468236138,696982703330274003277621201394617241899373,302259054529800367040696686,1733320387077744279796490441072,297430878405763610013012337,3050428136091370625695795515762,3773381483992360453135567819123,3169281252668854067275066937716,2436495720376259463441191571829,2466273982050450724810612576630,36749283289814641971577,302259202175839138057359739,308303240906033336071000444,696981374102783336584288512231770889916798,26043228021892487421968038046601605,3763492480381408740881655828870,3050406367162458202950262493576,36602664210315653419403,25475914766626949163754738743677325,308312391481982579375968654,301058836456188620449812880,84416119848346442007584596206913098133,24989077542822864908519858592584086,3773395991840173693417729036695,70456386216624323759461067773664432539,372358007887384040822149533,43204940494870398008804077117526118815,297423351269384840449135010,461828554846790351815905700,3050356800613450062417428124069,3050356800613450082208637424038,4129908215306549972306515071399,479948568225676996370370985,301058541254246842370396589,37930559510441501397422,297423793991242607867564464,24989077512599129068293976579412401,70457359891139638563532955323616924084,110873776565,696975387951878086046353748768250269405622,631607277945756658586032111525664624611768,115168022969,3773381483992360453135567294906,25475914766627096899847914417197499,1938453072505124126963317885607733932200381,308312981777792938081489342,302259497341767518455140799,22716853402797709424417319644860865,115168154050,2545513032866859723422497837508,195868859424670205243167173,227305210955793596409876934,303466651661380148934578631,276871759909884336914338249,116242878923,3109858930269051490465220039117,3763492480676610742045980365262,84566512080,102283252177,3773352469772257303686535320018,84567298515,379621450313938518376616404,25962752021863695313052498836361686,301050571432061101766021591,2436488466673677724694029636056,102821302745,3793203032468739777818262507994,696979375635865440794415236090395400507868,36749283285420354081249,3763492480381408725488492253667,2466271570988042082564615311844,31289353326164871647717,25962752021863695313034906650448358,25962752096817538850997489246409192,111947452905,162184964378319173067663356096038965738,113021063659,36749337333016075899375,257527470516024240295743984,3050424501787622185336264856049,114094019058,113020539379,110873252340,302259497341767517918794229,305885979634683029876969976,461828554846790343225610745,2416716485041508486718147039738,37339633152170875228668,696967412583903376551116235834102146798078,2436488466673677744486849548799]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 260931651722929706629624459063078591470991041881732446305134468890294316316097467175632820702666186945910386369030556227259023900576642252602788289724813330619800648092782447634394918286571623017545968833243435721552554824918265518868546824851164699357678948711019553770856988989472541862583822340598657873088101370421947152883425957673160450296926735868483626715126654193304173376620477914392029347645997924521738250386320543984864678010161425386599619870328301651732158745159286423518497746758308829937785705458540505888821485274872197246547901000756774122477269625696426009117633011956457214238415108058862791460722183414935441406296331633538783907650468450524573931240849408808261485945583202269300959541599179242614487619691060558727382678459885286733231734451566131523673225256270159026145066889104716207473331350503686068638894066601859547898289444336742526171053695278979393035955701777140319684905835115308480447385445082154330320708511687711694113787868407286720264340191409176674369154132997995995699005642898291467591565037415355848335595786805958743363334070183210443340969391682167268923685238189736538008928092981021633991375863454632928169041845154097205855681703984197265196818402649910702364400887714620780253261609342699687450704937326385304115246091447157589147718767539040957003782738574357900169208500693291522781019253551677060089602352160792187760701462236805423842194249763677392950218191941131959430934689456444721741605496188568703048695362467394009288029033566258544014735202538378748239634585558857160666262451654725720503359260960702105691015029794806614083213421242857046964236727995577222261981326215250564046521266406854590729105973156497505195637864966631793589763473617549811776446747950659393255163205071432479238894532396336043422548311633073559268642885620669119089702312775700768469849120445301587203330967759184006014688426451316294314810339653077513382739709624404447107738631891821499842300215231220498898665390153094579400321787028531642135417855661341426029646254747113847882439316173416445781307427930642821608095316235205534556269105466601067184745985823786324179081993011006330075530072159637847501989270544894309402126461100633593760129977161871073847113151743011721531839243903097468706561124881440474815930019778226305168908560315099463159599256822431563647430098153716275543005215288802267618685488619916156186169565859002368895149103064566256257408265071169727572485610348215157334564695069543634484599451146411481195367010478568969294620812278868403120477562924863985950890748886330985608703244339526260368207860331498051812676237930705858102790535246674716906649185009236915294180346416944952340829287310980895531845243388008017994892667370738662288440684925168623195533178243871405270579465912467918488238646291551882045232998529353675142562019712994491964807909521984424740144618024236944976773979879722377993713264153949520701875207979031016699138344133587217299466299065953815765437614728334272915809297089207794768745769184337563524610453473845746443538715193924070737970975435373957467159973823923906818180922152455188446577160438472296722068181196127212967000274845160759699368884219297136076014097598139255502313002063838042844552565898906357382130485507929676970078120158417772343257486452735747593773063479052461572277569628043085360259629032916606920619208966954004227330703666033483462999848674547370995144527815272941153704120216753601978624564968583812753232322609893474978492172415656219511350044097101879968490816868872963283437425095173555720794526651524293765709321515707932687809117177163472384839209104953258415977363606626843227388891424469928239472408614582006050400134540415458444867287000318920074658363932091483248064856538002485414541147088803331892723561048592697501250145035105997392293049578029727386007264317372093997042490377192801561156307294269510905077879807194830784752804090625085898122573409097436291938829624133543502240592213203468367845659197158727501664101832479214712113027263659914692646440441951042456566270578361940827318278385720714246716462806554663268223128366897091971390383406534458839109567292473955170012815833123191002149787263566712795887317615340910900196720701233621443931998209572191897738915421606106022870482359395225061429267453621186107045620042940468176557921335433192296580203740193724826626)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [372366714822651027402134016,2466199027616526871086307971586,36749283289818937463303,34831632655246777520649,93912364269010545984934015816963952972636479820301,3050424501049698372594478256656,2466271563903663596975080739345,3624823851101936661010415194646,696981374102783355927101626065837685215771,301057360662648111433388572,9317956058027188911068416241286539404453251273538647953960,32470161148251430588970,2228553225847625515833628430892,2436495720376259463439580762671,23909826915584906826291,297423793991242611088888372,295011108088938300936131127,33649779844097590301241,35420667275173707649595,36601258895891119215165,20284846164662158320711406885868096,23909718829193849737794,166172485690399667443894345174160052805,272041074722333990310548038,3773371812585659403318149386823,23909772878986988360264,32321614270791040504394,25962752021863695313034906650055243,24339961183164980600127593654915660,2436488466673677744489534001741,34240472037204135481935,3763492480676610709047746138704,301058836672403184003355217,459410703171527897864082003,295012731564574974148907607,20365421132186129965482570888614488,25962752021863695313052498836492889,2228553225847085059686940283484,25962752094399687247816819125555806,170826001016408639352698665720067134047,170826406763652843000556674286314066529,170826406763652843000466490143580623458,170826406753743277466789564439808447075,170825270938805472973245823393736430180,20852783347750058860645859951383141,20852595154266096137843747000423015,170825352009016720327063183548793492072,170826001046124037180516749860834644585,170824459503751488257478507340901126762,170825352009011882999660598612727435885,170826001016408639353779529630636053103,30108185147923100734064,32174472685761461817969,34535655966782998516338,33945143970446965805683,34535439789602838221428,24795162540335207420533,30107896891158669955702,36750039967126250623607,36750112020318482076280,442483380261475680100225657,336094070185633119124132474,423138205676134613663027835,1399406601705663050387139725111157526631037,285340291935918021595533950,272040779628476411782599295,372364058473490014717514368,379621450313938522672108161,295005647186089374683271810,297422908529495076428681859,279289906697023172663087748,3109856503562975099229216084613,493257378863210619048628870,113023029895,475112864947218479671546505,475123491568991181428036235,106578023052,489630601404366731524510350,109798986383,20852634768347943637926676004344464,20852634768347943637909083818300049,20852634768347943637878297492722322,20852634768347943637944268190388883,20852634768347943637895889678766740,20852634768347943637900287725277845,20852634768347943637961860376433302,20852694200351194982688992741823128,20852773428513709247026586285773465,170824784022306354281841286632023265947,30255578934535570723484,34682797512225863111325,4863988760683451040,2545476754760869476817643770531,2545476754760617275238511022758,423138205676125801732084393,2505892906980683557664488034987,2416677798529620899475105157805,1399393972254563795693032281971501666144942,290167876593017188353741487,170824053350413378387722914966929871539,166173459780896683451945461498086232758,285340734711818994744169149,2060145022143449308805405610715,2436534410725430145565474788061,3819512132756706015,6302370042040975483727241144914831190305893269849035510500,4576066273292423912,34240472021809630515946,170825352048630801584267473711277806316,170824784022289426811735665556609045229,20447046011897116604632826269274863,308312981777792936201655026,30831778316589461103425851427263223,51629064394322867532258047150112088699289348012240181237650205,37192960029468036305705,167502525477800362327216208234809529132,769330818396461924291472947431179669601183598191842098,302267467019820483630142262,32174472685761461916471,1377629194593401295419422526826369738511163,664272391165903886098524722651838063973181,27156778182317086839618,11463857198781193954094022804804801377462653771,170824053330606337759156830568543818572,20852842773707647909412966822843225,11463971548281233172398235485077221714888758109,308312391481982578569745249,28383351372887718955313113812110058451475590935604069183132661082108728162,3464772798202996675059942858533014632737729439479716705912792244818801,232516966586399000011597028517747139012995814824811483054790827131400021873531,769328991876248963902287069894286948312975316528665497,28383162630221574372470290795235279671209816343506654649208574625615188891,2436525944407211570107343934364,264782796933714012697236382,34978161647371867460512,422945898512435257821027593332609893602732432952899179699372561357,28383324403067220771011657282690022458073083034627726702334917509236298751]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 47026253468242187993831503118207455060223482470870130457397579433748555313074145224451613338650524567579228115812325131735925083054359209510028654393194460435355551382567060446900702988450978610598654344749344015503880466496928775689649486636293560711276007254818315635366003979673083518806065271631914460867843464723685940499483039906199483711536619261009354970034147914001550041116954810305416142691985266827410047780508713337080792316204815094752403671635665901342586174621919334318211268195791603518813330009975800037428262869487679863252571091783692646856613197183010760151289975394368831797948561199620181033891270894698994612493783425351739253237931418317735204567410696994561791752929431233187984954094639873806986617850648797450836416117427199434822263949482794946594310209658953879689648790200489531844547877353985474399754806492144403425687198606943370433365437599707383399212870959253838486979790460131823252667168854479704453985250096361421431165582314947437229797990447710381900564399441671993951490348398215008164497749914301849106485297501678117714964938248658921372670721729328071755227835701430821269786424488695057606630068247161542366637359182447286176810264754760827995375563782305865036993684162375888364511540960555845312784261316706113957270282418258640626088408125565318801505460751257337140393645711013432668539973344726104737115818548446365065268891737711150798126148190910676486323707987095528675241484031219454965561420950342219116465418789250646333992252118755437756777765561275439402669586873940001043756198966086034666889129818481040393300213227234458467968712821458748623961519920890589056926353804108935854161857556534438163035282804873437463647420923605657955203396200953836482118058871437600977446584414195094640988317411561545933957562189758928972495903395430028483204837434417821468698259299838853456404022094673336337234558625194864675100808873464682426743815335616977031136079650059422682921500109154747515313388720648986218015136815473544273230346505074363028931918571824439282468122227631096960708652866658788669437254662733977479719353719636670218935659036875998665349912885227286790055234569086193436773423865116584061665759701149605490588409637667409627077047739933066097237516954315203395218985121642125627665547511331690906542329056092360381034680912420312578167487550075131274833094511324144306422037707668063795823309493667601233465756441834084470773468179227557615179647847962529934450588895511144409282152258191344937835579438675196758708722067885959994839897496483248918638905769560734417667542452482043073316388224393023725935649114660242953724270528988986385209015240310540963607363116866705577638653239644220671750271697806323186144316762205815935603325528313110031621208996867230897583897454548814310280829765638866284189663135420688793838022273121897732494339750303534942991881381513850121047310027237573438041387605344320751466206964470368473577040551603459989490418134788662371197110905342781116477015497615581838744027945718622651376527805935730511309842733747349760289888011533801247145329813373943695899093777315903064906592647322534154658802748189552853592319598508289457896804252115299294469828095406828668241757566682606633289863267044592640310054352541878714375631011507217919361967125009295949822529619639283534894750521949338088901311055080775764533645873878329126637029297099595164446196126042480686330810654570026924788156706606363470391345554001898977347957372466783519907603384131324776695242)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [696981374102476294813105850433238800831512,20852783327198320233441938642572438,769331915147148904306129251827648140423991541947176101,166173297343346817027320409715485775016,696981374102783355927101626065837685740737,2228558066273847025726294824152,51628721100354473833235468819814999574470969104017808648213725,277154422952952319775224271699651990753,10304612958346393861710747389564132,30845766654107052020965,3763492480676610673863373526246,443691420259010822885676263,2387020430027524740010880537832,1248192556024252897748193200871352530198125431272707319,1248192556024252897750059400435963356154521565572306181,460609592719251970575701254,3763492480381300674281539540233,10385831797359241744817104956593419,279289906678997778231399693,680636517184281176642360187802761217316111,36601637270827585770769,82955900178,34535493832798366831891,36306615475246240863509,33649960036439988278554,3109858921414632362678089487643,3050424501049698372588841571614,22717170333585195676965467746669855,117291216067217618419757989511375169434893341103413,2069121502376488532258625379062502541661496,170824702932290484889074863503914308922,2436553755900015493231129433403,170824459503751488258325184070846780733,295011108088942715088803134,2297837972314715717163786212671,2238416850724183394544560215361,17039446328262478808135854632444340951551972674,2357267558304572857436169508164,156867727846910454503139608633998447941,295012731672674566862411079,2436538037945628872629344212297,2228535091959916952035344520522,696981374102783328122250460749541778822482,93912364214556061139952127062723235760605234730325,93912007397188366778840764057305047267413321061724,1350403942564537833399225782042702287705439,11463927984826296261887314791139585933987812705,11463808193468059264567933214413324294899111266,1399390646101271710861543089599667829740901,36455018197933184128359,93912007413525244759664144812450087445933829133673,20852763514109372607980103150343531,27451889966313866499437,25962752096817538851017280992875888,2436495720228595419067758450033,277154422952952319775224271699652515190,27009258248725089686904,93912453433873068303998884140232706812287814997372,1399393972254702428049223836753535356638591,297428959638095568348845440,2357267556533577324573147829633,1372184672503439754331684607323863545419145,20447154954256206821151155791467916,286547741313379242513241488,23041728512206245164304390127392146,3109856503562993133419739551129,10225193418219527299371861103900852836386578946086748231085,28042438110221288936879,27156489905753658496434,2476166622032429292946103637428,290166991149301650295330229,290167877673984457310770616,20852664483745623035421079568389561,290167581445112009000785338,696981373615926269470915442552304879703486,93912007413525244759664144819681751556982281082303,696982703574168047623575859793126546118081,33208084954392925541827,93911739766440661320531115771684172618791051072966,259947093583189105867265480,2297859734160186512993977931209,276876482852898333780481482,3050424501049752422387882268107,290175846667452899757823437,2270449032992933821782380903406934020232662,769325702917663899191852260088868213311974709514474969,301058541308287839143499227,691536856231969060364920366684918390986206,301050571432054504695731680,25385746407323602490850,2436487257009826217531498337764,4143813095423579621,273244834714925284021343718,3050424501049698372593137063400,168167626213903181131345639724951934443,4050661917871631396599383660013,3050424501049698372587767829998,18243686561002328203015378067816971579464816114,18243686561005654557808087485114705637470836211,388084079850297963568535028,3423140386208716278,37193103887343006946807,20040902584573217726409714872489468,20852595154266538013024786084009469,15416493386690639870343117385373183]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 190111282050800679998905840634388278810819076214427338177529394617313970110742605207509672145630165264260037006032702977007100264600559320997609902080228276691931491168154321022986572471242933822268856921361140231140425197037345403733155576847933955704860200299918436857687837097906846069683964061124431255129774134777789048952867817513894638023285960023034801976555782944898480127231600730143889765455421665793320417187263561583416189774356174602537075082795989628084211149486943810962021691477023618412222201231416745455956397273499084056408445553172000777382858935480677102244035155257753443442493752222009570316392523148420955423178055625818012294079642829241078656593667831139770411806798848743497939962395985612783574902800496336296443868407304881512264928583537045780732008566436862195050789038007328509064057716013429339798508436375840927454362897100041200733263656532774069622343866256575339435957339898909657983792295696973606856554463147292478564838211804956566251211099939288290577355099831963751274473614052008625556897499350832462103380520735877403368965008048361471201235804611553401901623235050303186485185212318325754997314478683573393689889130722410895566492060851173478705563436086383722420763193764411093179716974273746374486922210904552913161214055082631085397189945062348828911886307761558569885553236354961615505504607150784412705322332946348779613153549677428111275081898383969212028071830451403921905217886301116906466533273673645445692096125272945863905596364550806241900095169219649832294387754480785104725823077094790264751885551964331377044632193718460544193971454414239476482608279144730617885363772988831698394708775623706707090251201142097205930049634772586905920438910984106892460285051130030322478963573982090367425463899141424164321511104085644268027001101184660146013408265549924215460882878013702942500070236347453187425752766443281857346067907143698292346540673106965431090914693786228316827069173154084246949230890100150475741599608029657230863620072885813407493355644024478525107804875355614687468693628602567843823688532048355356388037736044280985497466874017171119016271349838624721786554122152463128927693616054937426920955802591694136597513706187343288662592619429115420989662363590643096451463996705921339126695710237004328470554950424324055075723317637518706730991837802519680615495665761583072188987307984770144764136920506296808806434187872386586293937217117436067868780682160022169301832608789645667582438819965689261060121264569445759551233456129700157956675294165491675631536380530137910877386155841899309257408581382298302590650059037730589946614684739446010779174390368165014971173623604585777463159624698776093946552429369121418424824683031870894917577643093987234110040242302840447234282445702615737210127297033140006665202233786872145881229472449616077344708897424405294012251496426064288488365107958221871964364774170923411838651939131631483182919831323137932959490322895052019326119972094080992566441187650735784991431875511668791836546044039987272725251084719546122820315212471797814416224976270271064678827990820588241525529540340012397005874819956898499213308079475207072438466302016680320760735063591663519006605731305937234875328938455240638643759797432560800635732288968030889854493205687770838795007486065816370378723754762633305241249244774634)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [261155133526676654541411843,222466703393909317098968581,1399406600569808488823489040211951918519814,93911695164952257290031654411517613569485066212871,32617663014660034663949,274454203490631046900323855,20852803128191220108032245828687378,2227012519653604516969650643044061765899795,295009779797257610433041942,301058836456188616423282202,3773352469772257303688146195995,85080896432393560500852723380489983520,3050435381382074904257051629091,36749337333015270102564,37930559352111826998825,1328608593064991703390007661587833806788138,3423138174298002987,170824053231562672135625161359838680621,3763492480381156539303864473134,305885979526585640750290479,2387032521352242679496432883249,2416735833167915194939288622642,4120019202840080170391631828540,93912587309132961585564981114558712404319160243773,93912587309132961585564981112345103115474014049854,93912453461097651581143937696665600202486639498815,3050387024349290319090063021634,203121970107112593835693635,262368634679266714182948420,3367345621852282959114673985095,36306507388855183971913,25962742118343085810029934066701899,19554233678300153756698561294374479,125627218587289243271293650236764362320,25962128096456822802563099775243857,297423794045288006176937555,2476149696628070683185024570965,238184952586128548187149910,2228552017807249618943145875036,272040631477986096472168033,2466202654393805274084086126181,170826001046119199853114164924768589415,285334240503053958726719082,2377054043947056028433671001710,2228552016921805903403476588144,256318840042486368486102641,85080490189924980418096507144166086258,11463835420706060002025831376407418477913577076,257528356446190115056555640,33797732162838648166013,291385954159734693022897790,170826325643915529528136873825137071744,25962752021863400147132925269546625,34978125583382422361731,4728307938215592944715457995365783331179533958,93912364209112208856810279164144477935302891542151,308312833285020260097529486,6302367049616729866070544976893973371934509620868993783442,2060175245436675758910058469011,299836036667092439093909140,243021246520722781740603030,308312391481989175639512727,1034583358044311657611519524814524665927320,33797822254624552359578,37192960029470452225692,39881383658228796870685496806610441887,307104351286022945397315233,3927605124642084515,51652612997558112589476,37340461887071689807525,170824053231551791065378866748884260518,442483380261466868974720679,459410703171512495842432680,305895129976440694243202729,295004614078322860752017066,1399405271585241242906166104072727897314987,297430878387744801109087916,372357417537512892522469037,291385954105702490733385392,272040041236183747312162481,6302334118695614481596126564968340791814453431701263521458,459410555597559907776632499,459410703171527889005483702,308312390563164690628417207,259946208121428378947196602,279289021235282238562309819,308311652477198167364376254,291384329711228145885451969,301055737187024657055356610,264782796915679820830971587,305891440501511969968035524,1267801730861713414372449490629,2486073775323033812326495164102,11463868090477095554057710456213962038921664199,1881896165367509749794790807240,2971186667866548685143282325193,2971128636475674098945734383306,11463911643958603358802281637120150572153444043,11463808181503871695567621153073529892659271374,4129922732009214690340228732623,20203657036208629072361686738441936,11463938873862037741872446130496173603452098257,2812711000024906160493820417746,2990941722028486155076035450579,10304702129925102784113584255571668,33832327020622881016240913838642902,93911828969441393944317902842879420570305654429399,5274040587752291319977939710023384,9087618921352024811390322480584409,85080734143368688331677951454622815965,85080734143368688774363780433075672798,84416120006802767036113277992681084639,277154422972770233947747054236986676960,85080734004719403193737504735049455329,93912587309125650588149688919315471117452165256930,213351479175056795790732156204454549219,83085512351595613066579389929799948004,696981374102783355927101626057038639699685,14317775398827192630992840816747663542198671078,152367255374054305724008349510814931680996633024232,1248192555934793988723529972610682611881254232887858921,769333741176549439098996199056395288758203559084726131,37339633152170874705782,276871612173775768615229304,170826325604291776864447805587153491841,769330087913273981287949606295957002203220019714201474,170826325485402379377663697876602591109,2436534410725430145565474985862,152367255374054307590207914121640978149123480033159,1677068371670753600593998911891938563757966,2387032521352242677289356564367,93912810283911192959103710446381843552922513184657,2228558066273847025726026192786,93912587216563528575161303157074478710021235939222,2505892904176598281485359749016,93911516568429885519076636403049000802009514252195,305886274782577214113617828,1399390646101400471133329278636534839908262,422945697032007890742758199114579148791323361923183267242632026041,422945697032007890742758199113249920795540865082708472939763210186,28383081742151036708222216565921324762367965937446558228679870739016062944,93911516568432544380716412815823640127739610535909,1904776274300288583395931210448914314174023427179709825102072137795307910703355903]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 8362002961557073901783499723199545400219468493021143313116937936393033990582908003138464222138703479268739829597616967074798372262390358362918446256728230783975829323194541384931410442843084802076876596181558597977739251520224528619755256049067689415890821284965840823255568317646825004978032599119159080924733680688064003184305415384506305849048170540752016212221462552425812349141067886807379492769246521809689883292516379735315643199161299102811641856642386519075152613241901060545309257028094781879138195541051870913292427683583639937539340874646938592460400313427670813564819827191184144919479529079631427116488592931713141073021948707986846450706048069091406617223245083690327127022470687170640599309926404333913263689997842796381887406973693362166801155367920571800705622862713665868956325910251093554559666901873752462286227810460514803752986191583781167120308576779677753949474341469390658353507773735335803873078138037159042321088041188376305157406254584177121824579376013990811692121165097092052373896051426822277964857321647795488389602886800451617366670824202806709369306868575117333461204469367231294197769773163408730443292703522279800615044477790692065914523807737768706931667057282334264783917443937423290387871924801731832099012843029175885744847073648928058715667573547635610441788880347588067060208377148447626491112233030855171008015033059231805498677584283431148633548659065939900315451335979973178963144720397832431086180207405664085595743522977221664625974095776308602640825601859746095495128181852597921659718847804436319829272280529300737627316433630260291887843119287020282176507472922913487922628782331030955030971458953118867898854874041751203685096862752968385134455913364572807645280403764633857395920944941991789956211691494153554011617227008332410025073208400083126222555736542693565079045163121091091520678976909450587560842863162784752313757572772932310631277123226553445823304949428770217227673709317030061699947310483578734447845598116972193889602813341500252515843391821301089650726012249052488187730469794224775511055374532476344454579321073458360624597664166888681767142060734850730688176976025167248431230680930718952248918289376485962555175478509655578826464701490959915410310271825741720910359316227642391306056193871142429998638541769506744100522638017796393370129594611880828901724847734169286939387435360352743352629134615898919117999695680315663149927191389258028651510468990926059330922284905013559757504933230024682178413795782956414736732487171008163763795886763879424801254968237082818917501582349166828498010575329731669774978494334180711402463506486714015165376580544379080844710075062342645827805914576939133543585626575663155054150596159658763133876132436020757924956701694795193223821577345278256364025727669396770521631958841256266780054092614346444092943082488861478749864779852409191089933374136704493302251347794331133608331514721560862835877293089664328350466585403244721944348329252311916245493522879523565130393811516934660976612474545905730242752730665482149066890310776280779466635995980357652981103994170490507993676875471026467350313744457511954599975645121221999361732708755187837430513606039154383025767947113854022311114916809688877465908622279865217432752741644003238974719378546950364317593378809933551339706408536054941172320718811751144342614163822352701327861978510068451867090706179411784788164844172877466336733048012763388767625850307046895113273085609126223067762702178491961545311815680155367910364450628203869223154660736132850941706368)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [93912631796250596387549500659322918662787588167742,696982703574187846202461666431055875577977,307104351141907755173976187,696982703574088819461061451322748981090428,272040189134397693611645053,11463808176186391725707921391243885938293348483,1399390647480564699218134519078454090537092,290167582454021683920017541,2228535090779487476296339363974,25962752021863695295038106232690824,299839283726515924628969610,379621450422038109479049358,290167877169581299045275791,20852832855680223196594833511159956,1842265156787323341012868405397,285340734711847580704872598,30911541116865416832086569659439255,696981374102545613409348063619647491840153,276871169560024181851691162,37634727007558166059166,25962752096817538851017276697385119,2386996251363792715008245799072,3050424501787622185336264333474,299838397850333873916516515,275666375576688145007286439,290167877601926863272843432,20203696714369596246749858442811563,291385954105731089848113327,5709671387402847277358333035455413774404753586,769327164419159667312408014427966064954438839638169781,5709682301697571530745411503067556399972751543,25962128096456822802563097896196280,2069076316738061166547399852491743299541178,2228553225847373301059013875899,297422760703314519340652733,2466199027616472814692344633534,11463938880508421149326350424978800449154455744,279289021235262444668557506,3050356800613450073411470661828,3050424501049698372592063322310,696982703574088823093889658419789171923150,227305210955813391914637520,85080895838114635599865763428180498642,11463938869209415109272620014291252227450869971,276871169560024183193868500,37930559319124327373014,2693850619857224027070871640281,301049538324314381729175771,11463938873862037731955627484623417893660924128,2080038451905889860620657827628615904205027,3050356800613450073412544403689,265995560126407549630191850,295010370147117773816502508,37339579100177643247853,25962128096456822802554302876915951,461844935573579579212273904,379627944792857958579607793,2436495720228649482054496196850,83767947852170636847154922111286425574822703072105674731362547,261214153717245681283727374615908063476,258555697725675849537919760495347374325,271183363685632550331803122609697462518,263207995710923055094380280248015395063,269189521691955176522447412019276945656,271847977683525008266957831098150820089,7871666421028168145925435583501682997246013176256879859963,686227028804981856320919252239480493132629619603269716063675422972,1224313086570641481034238185165617836119890290224077053,93911516187266441131599329797829631658528323279102,1224313086570641481034238185215184385073981024016472321,1399390640665090703031510222139627211790594,83767947852170636847154922111286653382386742479582050235128068,290166991725865760986798342,295009779797226828402891016,769323140918340678661844142424437593232071990066747658,290168910709783553533024524,227304768017763045266856205,2476177510334664025948669974800,769327164419159672629319987658066974587994539931736344,422945697424464450794442169912478157427477454053311562819604846885,297423351251339651318585638,51628672048511025553984875135761818264912600000878597767698727,1822460534305670535827316447528,2466271563903627561578576091433,643803781651498107510304053546,2386991416988733892787251747117,2416724952245188803124070226222,6302310171989725719031771282444142302554764286786553780530,2161644418734616682740754821109314071238964,1822468996195931855299094812981,93912230382854967414335478965782859984111754811703,950852806093569372071737760058,769331548924093442745105701113717308217403902488647997,2466234084398918037122417465674,290171271694831420379240779,31879288760580645820749,769323143817780600971258200376139213001832867377879376,37931063953182185494865,296219591114641966700992851,299839136603022275481704788,1851221156783989188807646457891859437590872,11463868090477095554062544535836668497499789657,20852595154266539093888696652929372,31436566948994058131808,301057360662522765765613925,11463938873862037731955620252959306845208975719,769331914299459212681242664677768390138314764292987245,769323140606086685750467506451122140234270746897160561,28383337886331362593718434326723061589071211911338316996506947604660001141,1822452069758609631605758138746,297428959638095574791592315,769331915236313762838492798549182653109696715147450751,37635645818847963879808,20284291498607521620078488072296834,2228560480287986919146734950790,6302340103542544544928339274227758418971010235280603355533,163514516476654276642881347005000980881,102317246523476110492938757676778194543122105964948,263872609708815513029985421266973235606,310731571322820520108890519,93911516568415927164628936117069119268114455337372,224884996043419553900435869,24795162366590892808606,680641837828475275013869633627040556947871,93911516568433209319183330450282684769608251480480,6302370035096790809148854274151402446230454708518736370081,6302367041941437539126124424228352958559625138433666062754,769331914522689917149640008746486694068725775999703461,93912007397188366778979419387957619570416964606374,30830530399284500387288126004828586,11463868092471262185185395356897457965312252331,36749301304219057396140,93912587194752887761020115302056283958561121769906,6239033039669561846287802067350551610269269467332628507462113685756962010529481329553893996182641857439930819,28383337892913380823003265802895737353247926566085517713570980746833172938,275661800676214423111211467,696981372966463282975253967034955984935372,6302295192328381669169996343467569535487855277822856141269,422944693210810374879498590866066015831879900777771785759407741401,11463938880509394724800412733710738537592658394,93911516552096331501163984216327823910298423400932,769323143416323629926324493444548475342244127113386478,769328625920818780939269293744051875651364590623562223,769323143416350852515678109096881752688803945540753904,51628770128223813826199867181138185367570757257983345694775795,13918337686785921270454014339002389611984398302159954818810008389010622590033864590379117508237823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 83667702390559923760727080272846764853168386470725794727805188532829149767784065735031705520006640937959341803560769919449604403760776103422430678035879311881319244056456572071895723031836490300923504020009524951447752669551549296326831392106783924040310552760913580535412918031899895210047888123091313376969397624791477595663005561882909214288872939098784500697696624747526566555290320032291382897118377122866978744075439979317747719713699571284944823317912977243811364296263604498053477028267776515934881178017033645927648575717694709169550123635930170940577129130926022721353673197118721812821976230623032981323129730148983863343523100663175573448877440606137784254189054686588412053066918249386980979903061557321441399834106240358361188246872643494820749052549596126589256047069151611017119131623565724172067181138576950652649190074191533920889686263476838366215243507261127282700524250497152238230951975829457649148081247830009953337177888322016814644356851864633637416011065770769998256904201737886135664934448498838582503504030279606959484445129768884594178289311020582813830041856065987131157689843895871346200209162715997049836713052469392371974627778309553392185589091476778455485076787936383637107218193188811458967160238982733526273077471293635288379807061266338635368686833916091712602064156302327296830949388922012561489703222198360049072728175902432943164459578108525833768750370774501697625676903383551594024111068861891087401814655477950174046204045616773965866396693798702865623526008612238782298620565705210708935381752639748216280400930664790798716423589376618005936002999301812159583204530582544683313072312396039572569789363351264469842755789036738778352491279736616840741391966127484397772362079280607271919246044977072856564258406078483803179454253444429641484599520362306337874331405094058935708233405658216416524238646635167737420505390520219375297512498014456045672595656045220360412828197234739666728139679297292322227525442769213283188362617629050888921384666770619103501462909147637413549791015178412391763114126252896989165784856762896539269814440758773463153546144322969915243299094863076698082938818157763907220437262030851276605760778209717945089157650168341707910332260451173712236530448338813135544306249680807096784442492584662341793081203019191153275443952963941616335207344316104733413643817438055596076461598939563543869016723238631041526547112653012074536507990519605775077812699878497825353644023422829701834485333744760656825291344363147105696831422885544209231867850203979346975105037870440793154710439750211662689807865929790517116007712894693769938006197720824621835218683510794601874499109398342738274863227837802093922590334403251737113748806710388027687622716630067636165945310736678754859126135825353366573519185970222372368118560100956773341019629628602665449023255100506830388536017451028927351560966635616498971547562441263610801809738860554702897567201333138524438701076892429688779652671905915206062904381537879332759689926262798872665708409535090427293530630949758534424223440506911122001398117570778445618608988924200476869128450781437068798885273897065302615589154872721370346775418499943446628472478635016021890270589237629343357176151061954983671888407988992471417930139492084500932728284655648691296787577807199907463761807663637979448109346507848493819442284941690963398478899115435085742683080058287276257125836393402770640150799262863958962043620811382412425671106099072545672489647398230275085356471416459135363481992010869498252314509520350385233892120420339526825695620)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [769323143460968679789421559795636205216661130844838445,31436548934595548846751,28383014182652949284825902311033977253483337643079492251685607867917998857,51628770161163869014454755204970233060365499456179498367490964,19472925775308602112489262551833497,3464748115232804167404858558091793900114776948898510291236324803255234,3356908326353656453351756429290754384388358470688959441119256519416789,1904765418791464214896216613408013211738277531897979439403035643938090837043223528,173989768263810090362455409367449161970446475465074268158858488807020259919641345579797603462070778486583331841048069744151960575]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 266466269491086067995524137050781986357028397769338843425408066795581945917608792153056521518282236237128592798153840321214590876651618620113020089569888358222863527474498942068568207994382961061338257288490898228943200442892643219182133773689872472172201719583419502832932371905370466075838702539798379540250106117936212242492195574133472898402194875723956293420402642681792124111486410741293695001634030237919044100759804678448422261113733443943482031860436993680209896618847500730940077561240574330690321209247053661124190575942821227480062286214174736662850083696111709664389281197794313482288786074864927396369518895714992610250828409467325895150932880266743242325831132564920982309240923654610692805038142964660150255883423250947140194035695607867589642461092938086163489528606191246550464244420175081352411240165169814153334669385788800968059156833153242513980062251394034584909109259396194792925141111246792264930635214629609205588556067189370444355167019804053297731893167105813744755310093959337295614207812956918025286895297834067183989342699413387693161144055354240956759215312883740406869228147745483699268045949545381111260506990087842028540755446640472787791441103276851248353036390322775506070491051863685826119202247395898391854907906832537931672518814611955947652969744127635367362560318453735460246716628929898562335439674851946008922149886657938969119318611303126902378884365648123032816689072161713720940488183401743843277727675787321603568372599893689149812364908824070543451915627278869696712811881683663199217977468102290565638344804156019410689709384871472067832036596076797283240813776401775259858429857271325259677798665200134197100975715561605607197326312391273327895784102673835140566566571298608010276611679146970903927619194873340262421548495098414567216945805546768488519861800945315859862167710940286388264446776194360582611141237871619422490775702337081163472078893613023447491277516725128455647300401642623985890464065545181056387534006002059901162288441176962923920866670003723232634755966782715347921056601722647121278198575908010442585956842393930520382635361387098794451854452260606671337476813713849610014669745157826359951847905666325534159644802461777985300515255467489404376955457143433305893203075832291681711404197921503069625090038406705335714188718870698002669263784507400696211986204253597101690058198234317677498560966307630567326092576555444771925621851824993473806713836186417706813636808880578355946206660993578468845153274931797309540573150268816419116551296234345800460602329713032682228955865065151441124604265536792257606293805640781293023052845991754835689696754935836366715092394812523909963686072801355244324856928039603293979543590505089248660053728980466194863005308012384419147078736465080688837028)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6302340107563948854303558984981717902876647882833605336121,85080734143368687593267697174912048189,6302358068322945379546103959551992679347011399320637807681,11463835420708088302410945501754815465077087392,93911739766459935207530307197322945425082569727138,4107749086650342592,6302328130921934438696458901769338437672577950711496481986,232515972627063875103227568348516662566427485222562175734794193810424836562131,1257898209219372878658545163476,6302367045962128137506147315300554529405266180982237469909,11463895317719071851832304172673666627329858775,1742414550712543359723908406505595391974620,93912230442754636610200295994454255920762922212574,769332279674901221819928500267458514924932335792561417,257528799204034895367740684,506867032056961416432733975368129488479668402288498771543262960911,257528356446190115055901971,257528208872217734170647828,20122586814078138540954730405567766,302259054529800367040470427,11463835420709467743967825499722308807340596636,422942081421414292863441675436071906909712960228592627178101710269,232516193631253015982605431127651000298125567783570638183800940821186948242890,297423793973223808626892235,232516193550364946248557202018661368302477801721011258078324631035449342598617,232515972627063875103129455700422457779195335653173907837284475345708572909046,2228560483682638289839984745976,41966082549765897090283491212597689829765801114453245298929255290393763327]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 22496331511703680105638595303571757712532038522062471374833650555864250683560757730598465530821061200878109193511108693863633781903464707298348632162085702362935613992591069322981424108315322161302346114534583159697212178641077000922970767736835407159229064085627143678564327552687425636586305617986450909116109801472877630377593358788873700821406254654215204763265770002461286937979033860655398215464439751818768697586306686597654303646318620633188142726104549470054085016995170946467205642655325320573579372639648746873085195166013530374248142777672646177190393772497777658804242026232731606129234122644781578151232129782670361579894137979056163782878717143051322004681028087680887918757251309260337933731615467251126410356660615422096197013603405798070147894421074605211860718738433577464592862828186891445443227106107913612419229587351452282163867910858461342624891850863211141276502823066434581556619672427883970346846254815793694354356116223218299254927626627349509148438818701530907937259258074294406351444610285215546247434156041672432278241897926595477493762622892937714302727609486136411548310897864541637831252061515066526509857865394956394489193084437220764302584374141046471858216419822381272719828414510743555897996306994447136743270153032719167754955247989253309048381409725747515883920187946424963013312634593866742231666599073822540483409391537449892695587081693662303082112782447023056288693829930844274879766212285368433525321105931666890740123823681885060706586321387640286848265411467179210620501807544433476414291679690495130094671794656182703238991633916157202006928018654739759472592571379116157015434950423360366922539852537368380992752011528675868549657065164193876708411352561615037653459871166181297121972427374980870905215302594998196646377301493882516941070221978085863580358058750537250255099195903783356826577914914203891449913826544438424154035979461589329092114673782913362218198231293065018233580015670373570410791496925707853346080500083848379861956956850126317576299489935660625988162510947122835570302039109830281184123686340838198024434809669764824372567953519490441732806960842124404280007741618882791736282848710152133023075730470110678167364806806560076038314899616231847106248253168071703897479850748120482489986234655476411251508451708018738250141532719226518159541978243118528678990266789197257444466190854649485990110411116491365090795332542665079157458267081904008327120140991624105087534064137483465514357195886632070292319806779404530232448024578874941134326993362330298358415232108998327600149941740859017533528791930204451108448930592609405641700340695447811705601090672881970641197144304925740761040814694369494546450396986068648347055853267038159826300843902194404102063714749824918634268889383077128029444072593726753954301170258263583227649340274347706222756983900136313286436592478421219089233568308331640858761236728715226204742445279587987261912387517686149503734254812)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [162183666145628870042725544627421126357,2456294297195490198988742467289,769327164419181450036188830782389946004953362049441503,11463808181503303649431299143305323246536629984,61873416999140797904386471602554869199175910508427126751043297,35126762546024131370722,6302295204020796213903881990615577885142117832647320182499,31731696813386354171620,27747164064665387048678,33208012896797813874407,36750166096499361029864,1399397960263317328376185160222188353625833,305891440447448977056440042,301049538270257989645082347,1399406600813237027826613800407869123206892,11463835420710441309512976952798211107701923565,10385802025136883935279261779664623,10385851615280202633383372511420144,10304702149267915897954249730957041,149452281075517758915272651083158685581008148045555,11463938871868195738249235028630635067469209332,10385851542738455350496855082737397,93912587222008046527055665130186364019858738781942,84416120105873029470470410794578517751,85080896432375420562882314982115385080,769323140962969396965252057695030180114953146248404730,12489898257260267394153936120323303738756767484,14168810935221840748286,170824053617833817710264332450040127232,11463938866549985334263263611432602291320397570,27585344862694772468870785960681220,297428516934256595875503877,2466273990020326973540907392853,36749967916137330679654,6302343096698343895222489266853877601263106078737817935763,36602447800010035339156,301058835699517911549026207,1267801731894731082500184088485,307102578254869648411500506,6302295194155258672267511435743906553597385329545789218812,422944492049258821033886832994507238418015205487702971349860261887]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 89805844725786627227950717609725279677614042375785373428902731038457401596673539630662221208953068118828330866983048082996417063509661383115658852260985354679636967755113645856625817369127668059234660884673849021586956036683676385473419907366758091547250496671517550531876047309982696926222836016883662357430690712688346242218528764276875537698519937071723798563258106656905399637814179617007548017879922331513732981600999753061886685777576284555066187342257196141804981390557046697732894657805494533707484499499559249961757513045259350904473288895232914158617916518879136924601372891604016239756846904466869715468796257977027686865246431702021125264380135355021675107445049669130546445062353831270961070561369771791694605098276045400597250435876053839409886589364303678968910463857609529257375006514725759766049250116943547918071268814313830474269685632536013670921965299739245641493989081843207214922342355290447401575036936208845856263385235608888362234528716920999823051518716714273532607949093546805951103269408122063719395072444628842856107196135085325860168403525545482176946564185305736872878716875995118434676784300210114569019263006750420163964539053118837600115674424851846795505017656228595496091115971361481761024470202564345283438354739201320380755075766036062730917196035031232737426920855178056668380087048194321606704934894302959188152799092060841255626465817532866445347975795837693453762115266228104345454346917624920297474327203527009293662074836736712889416923832591176417447645844756703568744455508242380034871333620373915394091384104635915234439069517471010845582976994351305708254220061604340022002590290070957575995555247557768005780984088473712519133656548039992818232439108218179240058398311785235043457509586738760145795046843805222466637617123361048464379226792926032313668336103024355429457583687651809027894522004233417982737770609199495819549147149176257060933085732855737612118936910969111951190864434923096513873689980638583941842960463384538070606599353152468111339872007722595908952167058204269508407903843095425495117531781982338585334943258712875589711553503043784934084315630977067713402291654510648529745819746426451149407449765795332664867962523864597159481460928091232636760803277751952314292749711267746422883980060488654621614874967531629407702183471292272980065209377140973007764636952496094747476932403690280590814937680649456850388977175590211694867051812036509135480822082330102950365327187990254215636997673283266063050736487286000849145967453331727615231721935579580611512830856833094446547008597494386162130411995422020733213260231310976172900084731543593602434632265107754479107537981402579503891647230801918757793567060225109117746731357218957786874107443101925409564346518806197463684230476568706133219562484716368735821288047230654298468061157941746970993699673112549097295922228858341256047347288459793304164581957946093034121686803476729683546520601850541804568878749908569010867325640876358702931910507318306475021857656210547221556180474222595908641853059086018962448)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [290164629966060217620406324,2377054044537694143150382391356,93911516579318920854740015204167057181644755476551,164844231250270890557362369942523748426,20852664478908886487088457955418187,276875449258699078823485619,259947093583189105867464884,251482546468226288100483254,166173459780896683451999504693614682295,30911660040108546434440618560200890,6302376028351860451519671894798189811491428314894749409470,1372178030095919432084833139194510875664589,33797804220431612354766,11463911646620061444117195817626259624662933711,93912631926946942480981980204389499141064758927570,151546921076557315087465407751392010504,252573441449161905890641610116424442121,307098446130153936842039562,252573928226992393530623672071119347980,1047157852548793273185121626111027229824359136616588546615848480245032553546179063870565294352,93912230382854967495465117380389721865667296633117,51628990870460250839782542829194340882443803048501355751153950,301050276302181319259103646,257528356446190116398080415,1047163324197285870275643821035311927499534340614619061903307565999824170625967720354412405158,256321348637542010306765223,93912587309132961423256173385590206271200414933417,2416730996874286876269943759277,167502525002367305317672434099403530672,1399409258376386577673953131167817655656883,1399393972254405339368003789355897922789816,2387028896198043255503705383354,93911516579318919718895323316219719872311272055230,5837251397929941996226756952213195885585175414705430636686340275478977,252573441607618231214372233678394139074,526613087456193161745887909236811803270631291191150633521521795525,290168910637725959495098823,232513652184292960541342855548427237974543503692407729801953046898343639392728,2386991415808124235677608485337,20528274684314352480884928457843163,301049243176385011509764573,6302373028252233265818823741886425618640921289696092266993,276877220794718876200477170,11240904201946077245576854656297719891614704119,93912587276453225234376056733079162059626938540541,301050276248127125394170366,31289353326164871586303]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 2602323357711853355104549539665429594647016363961926689523128171310747236338848543999327234017141103981301435380817985635434850917130722332228638531382841015940603213581514587708218294028286304022596923437721178738944468125912530439084962404234128299336109544361085478707294729571903211520790317051194346119258530818755711948422886391269178584520457761187436310327728120027500350742552010212808343942391872362884226879365711411889566143420012648292449649150600094604319767895841338273725150902308003747031009685331239917247161613283402766379105275887854654767627776781161018218389195103734726793770410393122018049485209490806508870503933266270342871549391754686833741350104932798958775638067391628513629791785756151678111212927353972086416289262180026183109981430552782241062520046998811892499026808697702296646476360848575896750027023000890765057759886153863199370274427080021541539645393087963343796714018037000645972696599566241811200466541919301638823727528012474935201169673063162602212967406279764851152447789925182611131097783711985644550669440586933649120472281759158316911218413941323831259695447706259716030040195269075073252110651887135910356671877671426007361503691043156065691588443508882304552255020185842035114439224554480396885148752209260452799477671045537007157345895889157584759592899264961335876920180921655045609776800396811358544551273998598708917648144407227500102116517053036403450523579804130855943718183045336410338971542469829320150072272121105742921609222851427216782487687611343413635799506216712974533173304216863626125636555848902440250078826969884114657352698497820364451092040353957269053338889444816144982289154025894043891165419590092148169349965101018478652031303299576178699694266493647087278785720939414751196286813644212248068626989140356734667727094980466722422600893271042961147681685414744278969744000488862515771735650332162454943685964048013697424610757856616049829328604169028097975279227966413106540831329880102368904371019210885420826047375352121176170989334869703587158841025507714499385377852992615044863332219676746009614055390577211241602269681344518838547325686051377532630129497818385437620906492715650736388043155072950412216170552077667573340162454008722845654017583501528134548372578852777506238947317847625263692130166027737328614867416962015374038708528411404285348812943502612938569224711983159640629814761344760369166009711804796759791767108887582811781109128998450663753745965385366864424674971666294469917445754120992063441966159298832448820258359798845707116828325689973855708501545529054996219321358187764996824190407464319739226154764592701045433971148218200096723668990965526451977056524270384050795545328708613290358273764216297173664565880010510270436478450484361850501983764977232310365881704936982396281469346367693356527791561629839378925290879323553608030877203251791801710812800062776175546397208168794222014049128823324982599675139972643224221718720136268723601367376825903011638124503113714249796833894977634285942081657344758668719958414734287341211598123271146129575038093732436827456064466253716608071032005133610429664724532)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [166173459780907564964967657078699663875,631607277945756658586032111525663819473432,25962752096817538851017276697518620,310727142879032831580185117,305892915628477941418533406,33832327020622881016240913838121503,2228535090779595582482363753211,6302340103543347475237884234255308698427190180682910311164,30830530401702795198710924717499137,11463808170868911775686695804957805832058577666,93911516579318919718895323316219719863512763114244,3109852876785516261938224767752,290170534095339431124181769,217631442927400348351374091,1399397959938313450237810216963498906624781,20852545568957447033973089781555982,20852704092984092456584977826849551,20852545578630329438502411000226576,20852664490999768374903452506399505,20852545590718997230751952984744722,20852545568957446493541134497096467,166172485690399667443894345171471868692,167502525477800362327216208232658150165,33184567588320923860712625866416918,37192960029468032148247,2486073775323033812324343784216,1372184672503439754331684571270876461703961,290175845820747581702447898,149452281075517758915312278462599833510728795202331,18243686654726288930086993540424644235962917662,20203657036208627991394417781416735,170826325485398752009746779901219185440,263872609708815513029877297498695574305,32211011927345643680418142244447010,34978161645170424455972,34977837320018503050021,290166991149301650295268134,422945295886103834715521091003523566153053248121236907152169673511,11463835420710441309549245170108507751972348714,51628402230521706544813667916125637019931152247967591007429426,25962752094399687247816815367070515,1248239693823019219147487314213606829848108152040366901,33103437949906317179175185865384758,32129882288931036998825717803655991,32860049034662497134087818849952568,1399390640665090696984519472327524396180281,1248239693823019219147487314213613470730035476535616315,11463808133646389796812116040915424431527732029,921985760318350760704077357091827231309036246023316287,11463808132981370071498217320806343823850971969,93911516230831225215484854607179211034651027022659,34535439787402737394500,37931099981979204461382,25680894312502955254600,168167626213903181131345639724950922057,769328991296184557522276511929228121101863403319206731,93912364209111543350376466669849324394641865843532,170824053320702817444909843556798571356,252573928623278292400632431446867747678,4314014412441134381022313306453074273165614518013634564148817277395817,232516856266313691469568846493117888508219203958576373776072222921800608031643,422945295861559947298255788808446481029234057163184466609694483382,422945295861559947298255788808445994221665203286394028807066395634,422945295861559954605986982906305909498893099470103947776569025527,127827493559366395999924959663127230638844912932916116690251638028487339541742614353978367]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 252113853846391460124688859965363541048217659346031305011712627613325113867545135769216765266183615521830575241234689379458433846936960448238351666401863881218155274747318254150596459150193141463034107017893026204319065047502360707725884665227246081761037719854476965664041573561591970043002805370522754581125727475319613539527249112605086702096675526695421117908635405803320283022356203487149289856684609034104200117671788339940632371644363024709233451026822669012643845504698052525910177929005672182662993484644515485439464971059201000324502331608625272083304410572183394490971233025582812917918871528557096380169608845015524177272702715673797101479189610898823810079810894416743833974137934705170673752977193832951048102673772961988834383217292740010989841365586363335900630920498858762150700467020063999871403988010326091234030192139523707469472562217652513192096325061798754150691361850873728055669097048912338849351594783539310360074638690849834360317124863968353570545897215908142200382272561654520901567269195137268932121939619475391791564570464201530261884932586229383475794893431203066487877992191159706565866453457207155445659780592474753186976800843181147207000124920610242120055958600907442435460759498943842942381575782404884376793534874050132533989602143939479528388541330681730681591636777497660896046538284548493393002759716042184461281785524869393368415801886478723913195305702053782122048543935976447544565548400258799427707989008743617924848169600064894651560433694808870673854992851028978604262915288307943877996427727854937272280574922663693026251271332125366279184850222492873096162505954162087208100940678768569473333683964887541335746866559296048019265302427236249337500340010376968027278789957112771348453220706356830615638199558543744747009737469449445510508669107456218468259432971677164722230129868948323934431632558491629379288731376132224492826471356667950371481587211877338731725496169345753545719790889226363430949049558059102305069552421669458787133020791282983232763062735276113204748549639516051959396255970559833080091711876875187015720961285003125677122202052922572142342499130814509927212417216495840553960736726019357505232753073297144720947759380275561685711392640344016505459980649288068598062021233960798047986686187558582392526165827862196524024846493791577169243441181719869275054131234496532627562541988999045546057912480904908132957677311786431336867281104902456938256011142911645192395321201802505545116283118023921851649659616392170208038008688747217189656908056221931906588218658737168423846641048094865297287430951633360443643090533282241908803852296487435871353951594318785131380132998476079753340939653616114930538664317728245452963618249620520459640669767753743863708385930883760200400233790911922885346579671768941670873606492328785365809886384654180210472851385439601618028285462079610854026180234532970001241856474647006184256959416414639420690496950416302055920643772350833899197258003586153480649685736024843988157295042546738831241043015392166532336222604780782109884564391710906666304800242859422655659436175902075141032529331600382419865575414741899304154724909016473890910277501661)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [769323143817802384361438005337982353716829219424478546,769331548924093442743563851693346670407081355799078228,1399390640665090700613658546881571843351897,170824053479184533310301741661338215772,2377070971565096013218553800029,20122567071118990886444800901522782,3050356800613450082207563687264,301049538270257990450390369,291380788044465580995552611,170825270800077598801278107148057191785,276876482852898336198141290,422945295910599804605964232275249377548343566135940693934455301483,85080734004695224972493117330371519853,11463938879178625087573890445761348542100153710,1328619227943772031500840053561825533797748,2545505776506883874185662702968,2545476752989765848770157225337,3783299521305122719464814519675,2545482806917248063697870923134,36454819997761696736641,304684728399037254392522114,93911516579318919718895323316219719881107365078403,2545503358655929273431312835973,20852634768347943637906884795049351,20852822954579532413102638482597258,24015472386006087626070777938879885,164179212079604906387400686774258279831,422939871072418844006631308985260013697682798300536797170064336282,1140875434271513266567243721699747098278394127231156923517926948964242867340491362782677509538,197459546353616039657781822346271913511667800023843397415042628845147705175576513713055142,70273707489834092467193875945113432514954196785925184381093454836089764746711912873341125872046745033,127827493529722716529313087421109742742119896917396600269513171696646914879335653568325106,127827493529722716529407462045793787382364231938125483110928202389554700469658904886683135]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 125988386072413624665903001716004916995363297275244062814454255335236747921666547971361424166196838799611189059205900192550552751820833785621094446294815163867910169949824853529036471312374761093395267539639552703602757970912554344767255320913312386353790231849694312974530331401412127286505152568518233269920658292632321097407993974072773381745956737092321197345688111751833184678787501044845686178211346639069610875729063614417255981614944376526754207427824240189490968102895904039532772292570285413160603829187547148729131193043416918153223226186013453105023249986007594400936811323633155091918613786086256320896752462658420376620954971657856877014444486386211272579196851188389586727861424191885532965685889595777131464816796884849110029032809960807668613617028832562222405874575054539598261662265535108791688978972320192916333110585765529252032964590428973668650769654541275536004964067025886759473149684863604373783008277381998076572124224187013978129122260719821877452805530303893542201887031865238136246885167477392521723057511898198832587947539834034015993222296380703586638258009793057460421012936272424619377252102661022795213379067318360200693786525207088986834324237490220998105572110977464361129684295936428331121463572222625370152928455924996410298007965016044085920431150582617273449952515327488089000535260373291813756058029780717366144836245059789341638753937455005865488314365508562784336900768222046111885313660259990636529137648658584847596771380060798475724097166796899196125935535432318159793073285904842462498740531742922146712098060170856158253914746891512727247288720668800024137515754429793139597147200113711962936026880450554836442030673899130809261488863562146372473540650174227623886496492607335246006554999272677974947896232937971697612656205433580941394217199301807993856703599990360092156635715780285495964124332029055953651334716425168466218980314623766745958425027775493266691215305869923774807303685210513079729810486707372996568776841312536925725187403017923012548022399360519896999812456447117059124519454397717022258917214013111479154308727108548772762683322991841860235787700019722435346529525582941157226687732348871405430714476127725112294124625903543425228587831518088597005228052151954006963122499983141531973387727211427930763981008996451538870201001470635970895462040856069270487146890838413377576259088648219738336650190791011639989449976022211221563173901059689230270604965446138504096281496489485220847910141116965391081573546459565734357952503137589886125696084364148836631679916901462357440265064746272416253198677412709621663203077011490556269378520228121053895100141572826033572942013186879645342620027099970666605615037370306744270482282880257546325481569088237438758504738663570879954170946816702605287892639984074042288071974717139744997503700994112936567847506257651680761200362752447033952342563910577022102698623024797551276797444523235126091530188253820)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [769331549905505906552362392989435855527353871038850791,93912497991782728273691167751927730523185947256554,2545487642620598588604700698378,422939869478449864244014409718738417137912154498083722944446605070,10385831735697826784412456428414736,297428516934256602317956884,93912230382835028994398705227689483063974086321941,1904769038951319121971133021852924555554759206658012491032237266699277937098532637,20852704102662583373982002908243744,170825919837184915654731673460098344738,1399397960506745872215604377462876671584038,170825920055134906973779738214161458983,2545482806917302135480701691688,2693845784153945568554172950314,23204334446100956482164211436693322,6302340103543347497015953688469084303975438747822310991776,6302340103543347453449841512620574111616710443603877341128,3464748113022455171954904060439729184615206588151215955571926136432605,1904773562079710530639169164018428578930533460178063556981046165797511991388973055]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 883962585597503538109351070809411740624147710294356664829476144964369358274428616161109089434368800692486824251070762414723208710547760845158738056012478018736578539816733706271440268992724076293966061799711271131308434331919036044959787803580303713114532391367758123397526424152293690276859457596337018514131530986680658064105878981274181819648802945195028108397448436231773604998468429350979656859013409231629785595259822146279059371392766354715775522208085571400311428670327579198454285367764623189236000628552330268602910915620825028121067877352372030532066495312557184757109869899454061739926525706210917897005857622590983829882736615759384546339830227746775240311604554678178109358597306463518548693583639884854580548241292680838509740546734540375840075703005517259296094429017061312773673065756567471238273805385176867821317374047808683430059487704604249123770735177936640435126869176720835338845702941221342071641542777172526403709354852825013452611303008349172968993958394422981243709253050289772747775151671599320302812673454108425439260904303958965228121637805825548327889222218154223100579930720419284826309955752712535491265782854855208797987025822640148465895009731193357676826844149764596222792882019122647290505659192433000236944771273384521757246752743016648351099074792009561194708123369155373491616501445617194330183258399607175806657531269094123127818721675547110828357586198666881494169786009584332130137080659209331159824837002898496526779163107046099615829166559954150404875716839475582734511316542927697209941550648694782828584535245378466907748607274086627359450041690958191069144344397575000247252648826214823768130126897768565295643883874404641961853337218079336409517892706090274608798123375554263200411830377304225580732704985372352535866258382833717206458246142977650045705332699464885183689989674992327722949162892844060175743646789081011743492272675185017974344021695955543358652376297804772475601087031015890422377610429262716272651415219825744660973346623954907714695771030728718260449662523218705310539389864538081095278331790793573710247732720255982144720410144127437526154093427314226505825897809134302201075410662860924073229994706888435520428566314059839668657384716471553241122650491501106867317082696909759147098624478379717715287987600727612693426874443390103914508564073998296131738432599114251627102550486654537429961998178034387570193497166972879440798559213500431314789326163896059837122556132966626501407344176599320253698055395312163368396975830681123550804935424374819779282644910696734625076877463417637069938809750342895687692183629090489295903282473298539518606736730075310897271601460314556769625191203173508133308869682644750427980158099035746720002512933658298095819041969545642520408103842643866638544309270092150025843586775004309280697689631471607213351588450790577316874387162866571353378656141631417741277012513785376)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [696981371668389068341547059902327607142656,11463960644619764482560926769664698330863544675,18600220886215853956607782705735491521761683835,93911516230831225215484854606736435116093477529984,422941077085136633552548751348099976900992492116379010669392865665,51628672060497167061472301681466601438886150143522062214277506,76337110009650566151506587615484447693936584581008886680299910,93911695175866552176989994866933039949345935862169,769326068560763869317914463585162746557249602569808293,11463971533655505952591757597652136147446311334,11463938866548281542499265113689822697698011559,6302295194155258650488775339083281227131812408330751486380,93911516579320915508000322640589436284036839287213,51628966287656333172440418054440693279115357413278803716483502,6302295170768645299939343801902866617266266362688148777391,93912810202215507702385402423266110034774210816432,170824459543375241955266155995700144565,93911516579318919475149871662742916539426102225335,422945697596071012045646192097514807155273669369755865980605475318,310730538034714313382963703,422944090559979976669647868110241693913649731607131688488433756671]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 4121232075210827535636830853111380435938756053408466224348256103034166849058466427187445352871303702076414257698010069671464846074832855845992807829663254627165656555473671209667078504246585121930814074252279393142859612317363363363486012833217952571568821958560585427552000534228121308239558959062376149783196198374098819136598097117433195360310487436144741516797147394552185827672042389981576673305045377739605636994644626970196517980515094097512717929928118301757806963046153012649080713878474570628576184166569902009842959369539693136294633209485224450610375084095861004773690607215795732771354486831833155188661503374385176167263125106499953995024481426566159714656627628828168586411755296487914411705677695610501363876628980671514509204755406090941453262315649623555393196038489491616121282186310155808451078873423776095105755538250261413154927048239182593825893960181737193031614120250374855109799213510603963732700426506158762930735872580034937635871423546217858302511134355047417675376901328786290629935846572904189911492025666698723410529263531379949403513500791232649140757698849047376910275856935803433366934902748804071945498173226133454932564938089721873827928058401425326123192178268093122061788591468951287731764792420276246966793583327482220918874809010442721102650967006581206628840646153607280176033294608972969278720075410133651057089925061392664506343323448129819927978695839803843675522624030281632492817232828458142628867054654498648657192431341353099236182411875151836169385140452694971177649474204173322857205343055759211102301483619533853558343312960738212416901579378520255395831138934246505238168740017598466267315920027183517276837034329520593045538211541939885501774302446685125678506719843434853018531373380618799474747269427256251163560301533953144406436846591887860827741842411864797419842702088007423921116469133182300184829347463811921097135461091367531934869060182156642249800077142468549464135465292051437885060081585659149093275611438910701619916036908220499020682059425790530164936553974346674511054802912450496701209575096665124059506195415838537068758339838807052991219499495771604302211504998938667256468143830863885119551474497046157557475120639901296947400584269401439533357241222011742005146011484525372404226377422492318025276475698468386830190444129225079452532322867542663152830931716602248639893787602384178785871114390390776234064479122883174260499523844158996976474566791357504290723710816122207895839318902278044039320128282398122559636543575523284421243041372958056862522473473806781004187420327060773493452578252692878143776852440264616152158067666991757539090369917925664455180745979397966717684247427983717995025656845856410124768871890961607979424700969578001824082192218328507564454228983897520866046477748441377267496624869994988271284898933439644262229652691362529488319164469131583965941181527246074878212442297648539204212017955871573904601565805631259433039682997272)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1399390646507127873229233498316149955144364]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 173 s13 10752 (Replay.Compact.unpack 173 10752 30248194000207317000832411518425561477587539460250251539686732735545769044151562539194211102794177626814699284282604076522760654233418078146167465058688494281264877653168469793138697847516954293026200866810232683383000049601946628909490149168998863372602862539425107678246496362943576779537763805102981936026112630302606495220196514918974619319962307245368391445813504170411003735430410555513446569562690988747291790974676749339452538328859077538470870738515481603992629973731435572711921579914596658754878591575829786237355416841014323346595164171762990098263741736587814513391111582692610628263454555256166068573617389317767527012424110220589564516993065626523781783722477278843313233883656124990722148040609007081170511487427528512092482365913232145459666159291025978858742782605306574464668991933684762496334040592048872211689780785084446589266496195657411176172459537604539470729600529020229421573503091819687422733075000)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 231584178528552284187732611306514797607616402730660659566349820857107299172352 := by
  have h := step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))) 10924
  rw [show get s14 10924 = 231584178528552284187732611306514797607616402730660659566349820857107299172352 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have bit9 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (231584178528552284187732611306514797607616402730660659566349820857107299172352 : Nat).testBit i → i=29 ∨ i=53 ∨ i=65 ∨ i=112 ∨ i=120 ∨ i=156 ∨ i=183 ∨ i=192 ∨ i=225 ∨ i=257 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (231584178528552284187732611306514797607616402730660659566349820857107299172352 : Nat) < 2^k := lt_of_lt_of_le (show (231584178528552284187732611306514797607616402730660659566349820857107299172352 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (231584178528552284187732611306514797607616402730660659566349820857107299172352 : Nat).testBit i.val → i.val=29 ∨ i.val=53 ∨ i.val=65 ∨ i.val=112 ∨ i.val=120 ∨ i.val=156 ∨ i.val=183 ∨ i.val=192 ∨ i.val=225 ∨ i.val=257 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
