import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187))))) (.fork (.fork (.fork (leaf 58638879653990817760051331) (.fork (leaf 11545744547843) (leaf 20342374440963))) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (leaf 39035280089091))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 109410601984131) (.fork (leaf 109411004637315) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 84122371432581) (leaf 110511187370117))) (.fork (.fork (leaf 110511187435657) (leaf 7379382255801213173892)) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))))) (.fork (.fork (.fork (leaf 41232558546947) (.fork (leaf 41234571812867) (leaf 111609893707907))) (.fork (leaf 111610027925635) (.fork (leaf 111610833232003) (leaf 111611906973827)))) (.fork (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 86321394720901) (leaf 112710479126669)) (.fork (leaf 112710479093893) (leaf 112711552966797))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 7600770206283894702214))) (.fork (leaf 7600842263877932630150) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316))) (.fork (.fork (leaf 82814444134824463330082835) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))))) (.fork (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))) (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 46730922074131)))) (.fork (.fork (leaf 46732801122323) (.fork (leaf 29138736029701) (leaf 46732801155093))) (.fork (.fork (leaf 46732801122309) (leaf 86321931657363)) (.fork (leaf 99516071190675) (leaf 99516339626131))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108525670547) (.fork (leaf 117110136283283) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 7822230218758660702340) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140563) (.fork (leaf 47830433718291) (leaf 47830836387863))) (.fork (leaf 47830836371475) (.fork (leaf 87421443301523) (leaf 100615582834835)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019))) (.fork (.fork (leaf 118208171532435) (leaf 118209782145171)) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715631349911)))) (.fork (.fork (leaf 119309428007063) (.fork (leaf 101715631349909) (leaf 6789122479188201341064))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584)) (.fork (leaf 7969822190145161560200) (leaf 1269787))))) (.fork (.fork (.fork (leaf 50029859659795) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (leaf 102814874558611) (.fork (leaf 120409073885339) (leaf 102815008776339)))) (.fork (.fork (leaf 120409073901723) (.fork (leaf 120409073868947) (leaf 1286173))) (.fork (.fork (leaf 121506840682651) (leaf 121506572230797)) (.fork (leaf 121506572181645) (leaf 6936696433977169445004))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8117288054694580748428) (.fork (leaf 8117414157133615939732) (leaf 8117414157133615939724))) (.fork (leaf 8117414155484147122316) (.fork (leaf 8117414157133615890572) (leaf 1302559)))) (.fork (.fork (leaf 52231030448159) (.fork (leaf 52231030431767) (leaf 122606218076311))) (.fork (.fork (leaf 122606218043535) (leaf 122608365592727)) (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918))))) (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022437905) (leaf 53328528793625))) (.fork (leaf 88521357631641) (.fork (leaf 88521357631633) (leaf 123705863954589)))) (.fork (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))) (.fork (.fork (leaf 123705863938201) (leaf 123705863938193)) (.fork (leaf 123705863905425) (leaf 1335331))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 21442960056323) (.fork (leaf 23642117529603) (leaf 91820295217283))) (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 8338730055520019054755) (leaf 1351717))) (.fork (.fork (leaf 29139809902627) (leaf 29140078338083)) (.fork (leaf 29140078370853) (leaf 24741763391493))))) (.fork (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 99517145063587)))) (.fork (.fork (leaf 125905424130211) (.fork (leaf 125906229436579) (leaf 125905692598437))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 6641602578041397330052) (leaf 8412490009117514285188))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 56627600613411))) (.fork (leaf 56628003282983) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 100617059360931) (leaf 127005875298467))) (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 101716705222823)))) (.fork (.fork (leaf 101716168335497) (.fork (leaf 128105521160359) (leaf 8560118009301034123428))) (.fork (.fork (leaf 8560118005452542083208) (leaf 1400875)) (.fork (leaf 25841543503907) (leaf 58827026571307))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 102815948431523) (leaf 129205167038635))) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243)))) (.fork (.fork (leaf 8633859947400709554314) (.fork (leaf 1417261) (leaf 59927477723173))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307602444))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 8781505959233624260750) (.fork (leaf 26941189365801) (leaf 62125695688749)))) (.fork (.fork (leaf 26941189333009) (.fork (leaf 62125695688745) (leaf 26941055115281))) (.fork (.fork (leaf 62125695672361) (leaf 62125695639569)) (.fork (leaf 132503030849681) (leaf 132503030833321))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 132503030800529) (.fork (leaf 7084346957107568115856) (leaf 63225475784739))) (.fork (leaf 63225475784723) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (leaf 133602810945699) (.fork (leaf 133602810945683) (leaf 133603213631667))) (.fork (.fork (leaf 133602945163427) (leaf 133602945163411)) (.fork (leaf 133603213598883) (leaf 133603213598867))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 101716973625493) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002839869819446395028)) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1499191) (.fork (leaf 105015777091751) (leaf 105015777091735))) (.fork (leaf 101717107859607) (.fork (leaf 105015642742935) (leaf 7010591510958326464662)))) (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630)) (.fork (leaf 1515577) (leaf 31339638497305))))) (.fork (.fork (.fork (leaf 66524279119913) (.fork (leaf 66524279119897) (leaf 66524279021593))) (.fork (leaf 101717107974297) (.fork (leaf 136901614297269) (leaf 101717107875993)))) (.fork (.fork (leaf 136901614297257) (.fork (leaf 136901614297241) (leaf 101716973658265))) (.fork (.fork (leaf 136901614280873) (leaf 136901614280857)) (.fork (leaf 136901614182553) (leaf 9150449853405299277976))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1531963) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))) (.fork (leaf 9224227824150620029082) (.fork (leaf 9224227824150619963546) (leaf 9224218816401005428890)))) (.fork (.fork (leaf 9224227823600260169882) (.fork (leaf 68723570810925) (leaf 1564735))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (leaf 140200551866551))))) (.fork (.fork (.fork (leaf 105015911243935) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (leaf 105015642808479) (.fork (leaf 140200551833775) (leaf 1613893)))) (.fork (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125908377215173))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 125908377182341) (leaf 7822338331541218279556)))) (.fork (.fork (leaf 8412634141899923931268) (.fork (leaf 70) (leaf 198))) (.fork (.fork (leaf 6912811079) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375))))) (.fork (.fork (.fork (leaf 15503909063) (.fork (leaf 14430036103) (leaf 15503777927))) (.fork (leaf 69521130762156212991049862) (.fork (leaf 44535120453701) (leaf 57729259987013)))) (.fork (.fork (leaf 57730333745223) (.fork (leaf 57729259986953) (leaf 99135754527527676485861384))) (.fork (.fork (leaf 114912455614661) (leaf 119310502125765)) (.fork (leaf 128106595147973) (leaf 110514274869385))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119311039013063) (.fork (leaf 128107668906183) (leaf 119310502125705))) (.fork (leaf 128106595147913) (.fork (leaf 74) (leaf 202)))) (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 14698520779) (leaf 15772262603))) (.fork (.fork (leaf 13758980235) (leaf 15772377291)) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (.fork (leaf 1679437) (leaf 44535388921925))) (.fork (leaf 51132727140427) (.fork (leaf 44535388921869) (leaf 51132458688581)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 51132458688525) (leaf 114912724082885))) (.fork (.fork (leaf 121509793849541) (leaf 130305886871749)) (.fork (leaf 112713566560397) (leaf 121509793849485))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130305886871693) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 1712209)))) (.fork (.fork (leaf 62128917192721) (.fork (leaf 101553901350691461298487368) (leaf 101553901350691461298487312))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132506252353681) (.fork (leaf 63227757764691) (leaf 63228026200147))) (.fork (leaf 63227623530515) (.fork (leaf 133605092925651) (leaf 133605361361107)))) (.fork (.fork (leaf 133604958691475) (.fork (leaf 133605361377491) (leaf 133605092909203))) (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 48933972369477))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 51132995625029) (.fork (leaf 51133264076869) (leaf 51132995510293))) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))) (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (leaf 9002984002601856041108))))) (.fork (.fork (.fork (leaf 9003002017000365523092) (.fork (leaf 9003002018649834291348) (leaf 1761367))) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 119311441748167) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135804116066455) (.fork (leaf 9076798002144061571222) (leaf 1777753))) (.fork (leaf 66526426882133) (.fork (leaf 66526963769431) (leaf 66526426882073)))) (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526426865737))) (.fork (.fork (leaf 66526426865689) (leaf 66526963769417)) (.fork (leaf 66526963769369) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 8265118743802991411352) (leaf 104576584825608357357961242)))) (.fork (.fork (leaf 122610379350219) (.fork (leaf 121510733439179) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725987057755) (.fork (leaf 68725718605909) (leaf 68725987057749))) (.fork (leaf 68725987057741) (.fork (leaf 68725718556749) (leaf 105180088500219139439820828)))) (.fork (.fork (leaf 123709890978005) (.fork (leaf 123709890977949) (leaf 121510733455517))) (.fork (.fork (leaf 123709890928845) (leaf 123709890928797)) (.fork (leaf 123709890863261) (leaf 121510330736797))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701911) (leaf 69825498701855))) (.fork (leaf 69825364451359) (.fork (leaf 69825364418591) (leaf 140202833862875)))) (.fork (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371954918370892693662) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)))) (.fork (.fork (leaf 9445746397716005191888) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))) (.fork (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848)) (.fork (leaf 9445746396616225063072) (leaf 63228831637603))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 63228831621155))) (.fork (leaf 133606166798563) (.fork (leaf 133606435234019) (leaf 133606032564387)))) (.fork (.fork (leaf 133606435250403) (.fork (leaf 8634112179769926238370) (leaf 1876069))) (.fork (.fork (leaf 107598678076773038304280644) (leaf 107598678076773038304280612)) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596))))) (.fork (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 125909316706469) (leaf 9003074085041039229124))) (.fork (leaf 9003074085041039229092) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092)))) (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 61029808136231)) (.fork (leaf 108203214782563847118798886) (leaf 131407277777095))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805324288199) (.fork (leaf 128108608413863) (leaf 131407143526599))) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295)))) (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 66527500755045))) (.fork (.fork (leaf 57731273498665) (leaf 62129454243881)) (.fork (leaf 66527500754985) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 66527500509225)))) (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 136905372803241))) (.fork (leaf 136904835670185) (.fork (leaf 8855486620552901755048) (leaf 109412288176133265261609002)))) (.fork (.fork (leaf 130307900137643) (.fork (leaf 131407411962059) (leaf 131407411765419))) (.fork (.fork (leaf 129207851638955) (leaf 138004481532075)) (.fork (leaf 9224444023324234498218) (leaf 1941613))))) (.fork (.fork (.fork (leaf 62129722712109) (.fork (leaf 68726792478765) (leaf 68727060930661))) (.fork (leaf 62129722662957) (.fork (leaf 68727060930605) (leaf 68726792429645)))) (.fork (.fork (leaf 68726792429613) (.fork (leaf 68726792233005) (leaf 132507057873125))) (.fork (.fork (leaf 132507057873069) (leaf 132507057823949)) (.fork (leaf 132507057823917) (leaf 132507057627309))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007367613317292) (leaf 1957999))) (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767)))) (.fork (.fork (leaf 69826438324271) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (leaf 140203907735783))))) (.fork (.fork (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (leaf 140203773452463) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 132507057856689)) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818464107209818288) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (leaf 114) (.fork (leaf 242) (leaf 7986913395)))) (.fork (.fork (leaf 8255348851) (.fork (leaf 7852679267) (leaf 7852679251))) (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))))) (.fork (.fork (.fork (leaf 7986896947) (.fork (leaf 8255332451) (leaf 8255332403))) (.fork (leaf 7718330451) (.fork (leaf 7718330419) (leaf 7718199347)))) (.fork (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (leaf 16577880291))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 16577880275) (.fork (leaf 16577880243) (leaf 16846315747))) (.fork (leaf 16846315731) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))) (.fork (.fork (leaf 68727597867123) (leaf 66528306159717)) (.fork (leaf 66528306159701) (leaf 66528306159669))))) (.fork (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629)))) (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (leaf 9298276040562678857908))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69827109511283) (.fork (leaf 66528440377447) (leaf 66528440377431))) (.fork (leaf 69826975260759) (.fork (leaf 140204444672243) (leaf 136905775538407)))) (.fork (.fork (leaf 136905775538391) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (leaf 135805995245751))))) (.fork (.fork (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136904835801273))) (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (leaf 69827377979507) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 69827243696235) (.fork (leaf 140204713140467) (leaf 139105067229371))) (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (leaf 138005018534075))))) (.fork (.fork (.fork (leaf 2072701) (.fork (leaf 70926889492573) (leaf 68726792364093))) (.fork (leaf 114852675792889672658419804) (.fork (leaf 114852675792889672658419772) (leaf 114852675792889672658288700)))) (.fork (.fork (leaf 114852675792889672121417788) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 2089087) (leaf 115457138711704186634747998)) (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))) (.fork (leaf 9445881521099734106302) (.fork (leaf 9445881521099733975230) (leaf 9408965512754617893054)))) (.fork (.fork (leaf 70927023841401) (.fork (leaf 70927023841393) (leaf 70927023841377))) (.fork (.fork (leaf 70927023808625) (leaf 70927023808609)) (.fork (leaf 70926889590897) (leaf 70926889590881))))) (.fork (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 3187075))) (.fork (leaf 3195139) (.fork (leaf 3219847) (leaf 3227907)))) (.fork (.fork (leaf 3252619) (.fork (leaf 3326211) (leaf 3350935))) (.fork (.fork (leaf 3416479) (leaf 3449251)) (.fork (leaf 3482023) (leaf 3514795))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3547567) (.fork (leaf 3178765) (leaf 3457297))) (.fork (leaf 3358995) (.fork (leaf 3408153) (leaf 3473689)))) (.fork (.fork (leaf 3490073) (.fork (leaf 3522841) (leaf 3211559))) (.fork (.fork (leaf 3408169) (leaf 3457321)) (.fork (leaf 3244331) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (.fork (leaf 3457325) (leaf 3457327))) (.fork (leaf 3391797) (.fork (leaf 3424565) (leaf 3473717)))) (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3547567))) (.fork (.fork (leaf 3195205) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3211591) (.fork (leaf 3227975) (leaf 3490121))) (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3342667) (.fork (leaf 3211601) (leaf 3244369))) (.fork (.fork (leaf 3391829) (leaf 3424597)) (.fork (leaf 3490133) (leaf 3408215))))) (.fork (.fork (.fork (leaf 3490135) (.fork (leaf 3178841) (leaf 3359067))) (.fork (leaf 3178845) (.fork (leaf 3408225) (leaf 3440993)))) (.fork (.fork (leaf 3514795) (.fork (leaf 3391845) (leaf 3424613))) (.fork (.fork (leaf 3457381) (leaf 3457383)) (.fork (leaf 3457387) (leaf 3211631))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009))) (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3252619)))) (.fork (.fork (leaf 3375481) (.fork (leaf 3408249) (leaf 3424633))) (.fork (.fork (leaf 3449251) (leaf 3473785)) (.fork (leaf 3506553) (leaf 3539321))))) (.fork (.fork (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485))) (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021)))) (.fork (.fork (leaf 3473789) (.fork (leaf 3506557) (leaf 3539325))) (.fork (.fork (leaf 3359103) (leaf 3383707)) (.fork (leaf 3408255) (leaf 3441023))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 67) (.fork (leaf 195) (leaf 10201653272))) (.fork (leaf 12885426183) (.fork (leaf 12886007872) (leaf 12885426187)))) (.fork (.fork (leaf 12886040640) (.fork (leaf 105562780467216) (leaf 105563317338136))) (.fork (.fork (leaf 105563719991326) (leaf 105564793733166)) (.fork (leaf 105565196386356) (leaf 116560312827956))))) (.fork (.fork (.fork (leaf 125356405981236) (.fork (leaf 12885549120) (leaf 13893107776))) (.fork (leaf 116561118134336) (.fork (leaf 123158187999296) (leaf 125357211287616)))) (.fork (.fork (leaf 131954281152576) (.fork (leaf 136352327729216) (leaf 139650862661696))) (.fork (.fork (leaf 125358553464916) (leaf 131956697071716)) (.fork (leaf 136354743648356) (leaf 136355548954736))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 1 0 [0, 5, 9] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 17] (by decide)),⟨(m.upC 1 1 [0, 5, 33] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),⟨(m.upC 3 0 [1, 11, 19] (by decide)),(m.upC 3 0 [7, 11, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩,⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),⟨(m.upC 4 0 [0, 20, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩⟩⟩,⟨⟨(m.sepC 5 (by decide)),⟨(m.upC 5 0 [7, 1, 21] (by decide)),(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩,⟨⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩,⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 13, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 13, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩,⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)),⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.upC 9 1 [1, 25, 41] (by decide))⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),(m.sepC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 0 [11, 8, 14] (by decide)),⟨(m.upC 10 0 [11, 8, 42] (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨(m.upC 10 0 [8, 14, 42] (by decide)),⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [8, 14, 42] (by decide)),(m.upC 10 1 [8, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),⟨(m.upC 11 1 [9, 15, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 0 [14, 8, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 8, 28] (by decide)),⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),⟨(m.upC 12 1 [8, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [9, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩⟩⟩,⟨⟨(m.upC 14 0 [15, 30, 46] (by decide)),⟨(m.upC 14 0 [10, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 7] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 13, 11] (by decide)),⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 47] (by decide)),(m.sepC 16 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 16 0 [17, 18, 0] (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩,⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),⟨(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide)),(m.sepC 17 (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)),⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 1 [16, 19, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 17 1 [16, 19, 49] (by decide)),⟨(m.upC 17 1 [16, 25, 49] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)),(m.upC 17 1 [25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 50] (by decide))⟩⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)),(m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [19, 26, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩,⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.sepC 19 (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),⟨(m.upC 19 1 [18, 17, 51] (by decide)),(m.upC 19 1 [18, 23, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 19 1 [18, 27, 3] (by decide)),⟨(m.upC 19 1 [18, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩,⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 52] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),⟨(m.sepC 21 (by decide)),(m.upC 21 0 [17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.upC 23 0 [22, 21, 19] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 0 [22, 19, 7] (by decide)),⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 7, 55] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.upC 23 1 [19, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 16, 56] (by decide)),⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 16, 56] (by decide)),(m.upC 24 1 [28, 8, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 25 (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩,⟨⟨(m.upC 25 1 [27, 17, 9] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [27, 30, 18] (by decide)),(m.upC 26 1 [27, 30, 10] (by decide))⟩⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.upC 26 1 [30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩,⟨(m.sepC 27 (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.upC 27 0 [19, 11, 59] (by decide))⟩⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 19, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 59] (by decide)),⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [25, 19, 59] (by decide)),(m.upC 27 1 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 1 [19, 11, 59] (by decide)),(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.sepC 28 (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))⟩⟩⟩,⟨⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 14] (by decide)),⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),⟨(m.upC 30 1 [26, 22, 62] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩,⟨⟨(m.upC 33 0 [35, 41, 49] (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [37, 41, 1] (by decide))⟩⟩,⟨(m.upC 33 1 [37, 49, 1] (by decide)),⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩,⟨⟨(m.upC 34 0 [35, 50] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),⟨(m.upC 35 0 [34, 33, 39] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 39] (by decide)),(m.upC 35 1 [34, 33, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),⟨(m.pinC 36 0 (by decide)),(m.pinC 36 1 (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 0 [36, 45, 5] (by decide)),(m.upC 37 1 [36, 39, 33] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 37 1 [36, 53, 5] (by decide)),⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩,⟨⟨(m.upC 39 0 [47, 55, 7] (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.upC 40 0 [41, 42, 56] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩,⟨(m.upC 40 0 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [41, 42, 56] (by decide)),(m.upC 40 1 [41, 44, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 40 1 [41, 56, 8] (by decide)),⟨(m.upC 40 1 [42, 44, 56] (by decide)),(m.upC 40 1 [42, 56, 8] (by decide))⟩⟩,⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [40, 43, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 41 0 [40, 45, 33] (by decide)),⟨(m.upC 41 0 [43, 45, 33] (by decide)),(m.upC 41 0 [45, 33, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 45, 33] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)),⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.sepC 42 (by decide))⟩⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 40, 34] (by decide)),⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩⟩,⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),⟨(m.upC 43 0 [41, 47, 11] (by decide)),(m.upC 43 0 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨(m.upC 43 1 [42, 41, 11] (by decide)),⟨(m.upC 43 1 [42, 47, 59] (by decide)),(m.upC 43 1 [42, 47, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [42, 59, 11] (by decide)),⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 43 1 [47, 35, 59] (by decide)),⟨(m.upC 43 1 [47, 35, 11] (by decide)),(m.upC 43 1 [47, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [35, 59, 11] (by decide)),⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),⟨(m.upC 45 0 [44, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩,⟨(m.upC 45 0 [47, 37, 61] (by decide)),⟨(m.upC 45 0 [41, 37, 61] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 42, 62] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [44, 62, 14] (by decide)),⟨(m.upC 46 0 [42, 62, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 0 [49, 50, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 0 [50, 56, 16] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩⟩⟩,⟨⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 50 1 [51, 58, 34] (by decide)),⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩,⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),⟨(m.upC 51 0 [55, 35, 19] (by decide)),(m.upC 51 0 [59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 19] (by decide))⟩⟩,⟨(m.upC 51 1 [59, 35, 19] (by decide)),⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),⟨(m.upC 52 1 [54, 48, 36] (by decide)),(m.upC 52 1 [54, 36, 20] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩,⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 61, 21] (by decide)),(m.upC 53 0 [55, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [55, 49, 21] (by decide)),⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [49, 61, 37] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 21] (by decide)),⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩,⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.pinC 56 0 (by decide)),⟨(m.pinC 56 1 (by decide)),(m.upC 56 0 [57, 58] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 60] (by decide)),⟨(m.upC 56 0 [57, 48] (by decide)),(m.upC 56 0 [57, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 24] (by decide)),⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [48, 40] (by decide)),⟨(m.upC 56 0 [48, 24] (by decide)),(m.upC 56 0 [40, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 56 1 [58, 40] (by decide)),⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 1 [60, 40] (by decide)),⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 61] (by decide)),(m.upC 57 0 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 62] (by decide)),(m.upC 58 1 [59, 56, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 42] (by decide)),⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),(m.upC 58 1 [56, 42, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 59 (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨(m.upC 60 0 [61, 62, 56] (by decide)),⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),(m.upC 60 1 [56, 44, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 61 (by decide)),⟨(m.upC 61 0 [63, 53, 45] (by decide)),(m.upC 61 0 [53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),⟨(m.upC 63 0 [62, 61, 55] (by decide)),(m.upC 63 0 [62, 61, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨(m.bitC 0 1 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 5 (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩,⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 11 (by decide)),⟨(m.bitC 5 0 (by decide)),(m.bitC 7 3 (by decide))⟩⟩,⟨(m.bitC 8 0 (by decide)),⟨(m.bitC 11 1 (by decide)),(m.bitC 11 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 11 4 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 18 1 (by decide))⟩⟩,⟨⟨(m.bitC 19 1 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),⟨(m.bitC 21 3 (by decide)),(m.bitC 22 3 (by decide))⟩⟩,⟨(m.bitC 25 1 (by decide)),⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨(m.bitC 33 1 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 34 1 (by decide)),⟨(m.bitC 34 2 (by decide)),(m.bitC 35 4 (by decide))⟩⟩,⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 5 (by decide)),⟨(m.bitC 39 1 (by decide)),(m.bitC 39 2 (by decide))⟩⟩,⟨⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),(m.bitC 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 42 4 (by decide)),⟨(m.bitC 43 0 (by decide)),(m.bitC 44 0 (by decide))⟩⟩,⟨(m.bitC 45 0 (by decide)),⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩,⟨⟨(m.conC 10 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩,⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 50 3 (by decide))⟩,⟨(m.bitC 52 3 (by decide)),(m.bitC 54 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩,⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),⟨(m.bitC 59 1 (by decide)),(m.bitC 59 2 (by decide))⟩⟩,⟨⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩,⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩,⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩⟩,⟨⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩,⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.unitC 32 0 (by decide)),⟨(m.unitC 32 1 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩,⟨(m.pairC 2 0 31 0 (by decide)),⟨(m.pairC 2 1 31 0 (by decide)),(m.pairC 4 0 31 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 1 31 0 (by decide)),⟨(m.pairC 7 0 31 0 (by decide)),(m.pairC 11 0 31 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 31 0 (by decide)),(m.pairC 22 0 31 0 (by decide))⟩,⟨(m.pairC 25 0 31 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 31 0 38 0 (by decide)),(m.pairC 31 0 38 1 (by decide))⟩⟩,⟨(m.pairC 31 0 41 0 (by decide)),⟨(m.pairC 31 0 47 0 (by decide)),(m.pairC 31 0 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 31 0 55 0 (by decide)),⟨(m.pairC 31 0 59 0 (by decide)),(m.pairC 31 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩,⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [36243148800,37316890625,39464374274,43759341571,39464439812,43759407109,39464570886,43759538183,43759800328,46182978195466,81369497767947,327691245096972,362875617185805,362876690927631,433245435105296,362878838411281,433247582588946,433251877556243,332092513292309,340889143185431,393666775060504,85771840229402,94568470122523,367281180872732,376077273894941,376077810765854,499223113076767,499224186818592,27651248161,57720213539,62015180836,62015639589,57718050854,62013018151,178140481753129,230917039886378,230921334984747,230917037920300,459649822396461,477242008440878,477244156055601,512430675628082,477242006474803,512426378563636,398961164933269543421546550,58794086455,63089053752,55033827385,63089512506,63086891067,34536232497912903700541,178141555494974,204530908565567,178141553659968,204529834561601,239718501879874,204529832726595,459650896138308,486039175204933,521223547293766,450852653797447,486039173369928,521223545458761,21745864779,25503961165,29798928463,32174977212080062009424,208931102888017,195736424386642,477245766996051,490440443531348,543217001664597,477245765029974,490439906529367,472846644777048,490439904563289,543216462696538,490441517404251,486042933760092,490440980271197,490440978436190,481642737930335,34536448719079703908448,244119770468449,244119231500386,525629111111779,543221297156196,512434432610405,525628574109798,543222907768935,525628572143720,543220758188137,521231599505514,525629647851627,525629646016620,516831405510765,552017925083246,31947657327,33021399152,31410196593,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33020809336,33019236473,26577834106,26576785531,22281818236,66311590013,67385331838,65774129279,65773604992,65772556417,67385397378,66311000195,66310475908,66309427333,67384742022,67384217735,67383169160,60941766793,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312835670163,257312834621588,257308539654293,547622564827286,547622564302999,547622563254424,538822176313497,538822175264922,538817880297627,279308438048924,266113761120413,266113760596126,279307900129439,560817778692256,547623101763745,547623101239458,547623100190883,560817241297060,560817240772773,560817239724198,543220758712487,543216463745192,279309511921833,274910928015530,274910927491243,279308974526636,556420267085998,560818314645679,560818313597104,552017925607601,552013630640306,3723878398533908715133967536308,35421856170492501987510,295012731564574974149791928,2416686261896018120986900336825,2476109802223759511185823535292,295005647204103767823323327,33588581533914097254983533853282500,311907879299243541086212294,23909610725211147210951,10469216456,36780085450,38390698188,40538181838,44833149136,11543089364,37853958358,38390829272,41612054746,45907022044,116561923903709,116561923379422,402469848453343,411265941475552,398071264547041,398071264022754,411266478346467,402469311058148,402469310533861,411265404080358,411265403556071,391704363136410020340699368,391706724319651455163306217,31289353326164871090410,33650536567599693697259,394124871286943072905269484,33945864629959086248173,191337842970862,200133935993071,186939257491696,472847183614193,481643276636402,468448598135027,481643813507316,472846644646133,481642737668342,226526510551287,235322603573496,222127925072121,226525971583226,508035851194619,516831944216828,503637265715453,2525699939344351588937154498815,3050428136091370625695794991362,257527913381994995692802308,2079954478262363281442927644933,276870726549865660946780423,111947714824,110876397833,3733767402735228284338795843850,114094936331,4209126706414113260082641113356,461828554846755158853521678,473913975381508598435877135,2476177510334555939557612818704,494455678061052546466844946,2416750342639204063090515775763,2476152119350389026210031046933,113021456662,102822875415,301056917940763964056211737,291385511383846930658562331,20771653705709708026163038458679582,3268312835528038054057002471712,291386101679666085457367330,102823137572,102286266663,113023684904,28042366043830084112682,229723062631056051436032299,478750269027835068952154412,102285480238,696981374102783342633197795423551758405936,3819501137640591666,267200943162201960253231415,308304126367774272855937336,113022505273,27747218134252147839291,2535609513438380717716632736060,37783417958417406103870,309521760131528172886528319,470287788290532664729211207,3367337156862788469287586763081,8600633083084023788327799076557131,67797605706495997883648211980384342351,309522645683378482124132688,83086648552810605844948581005076336982,302266581756288517379789143,105505788248,3723877189608053071708579172698,309521760077484981921517916,461828407236833154376339807,3763492480381354750471275680098,309522645521242297663721831,10304702164991478401066422056653160,111948763497,28883300220580992939598538756723051,301056475002715806500065645,309522645683343297752043886,10304702166201142054406405964435826,20771653702081897369456455469699449,301058541308290038167736698,102286004604,111950074237,4129922732009881355041239863678,102284038527,309522645737421677652578688,82956292481,3525797111177821447951515521410,37634727005355653271939,301050276302176920407773572,114095001989,284125610047548079492993415,3723878399419406515654096589192,302259054529800367040696713,2535609513438380752900200042891,3773381483992360453135567819150,24339961177118580650671964993720719,2436495720376259463441191571856,36749283289814641971604,302259202175839138057359766,114094805399,3763492480381408740881655828890,302266581756288516842918299,3733781915305984538622387294620,691534197451538212190534726467527252087199,85080896432399607344424866670119424418,29856974740725743986936139547644323,4159629665732441675994727584164,301058836456188620449812902,24989077542822864908519858592584103,70456386216624323759461067773664432555,309521760131547963826409901,372358007887384040822149551,461828554846790351815905713,30992789678531565930422283925426610,30992789678531565876414272769593779,30992789678531565930457468298039732,1938453072505124126963317885601132298506678,30506011840789780536677421177147832,479948568225676996370371002,24989077512599129068293976579412411,479958604479581744309408189,400169500385016218778800574,70457359891139638563532955323616924097,115168022978,116242682307,3773381483992360453135567294916,3060338910847023991884305273285,1938453072505124126963317885607733932200390,30830530399284500837764636974944712,30506011848043778176258150432543177,302259497341767518455140810,114097164747,29856974740725743986936139279012301,2047375332365407694500056957029573159162318,253228318989209752806616308309103350228,2436488466673677722497690833365,1257898213499594034883698889176,195868859424670205243167193,101209379290,3723878398533908723922275439068,3723878398533908688737902825950,3763492480676610742045980365279,2436495720376259463445486866912,115169989089,3773381488715303467134850044387,5709671416650001142840271284790201343992959462,30506011840789780536692826153062887,2060125676673734074760981287400,111947452905,309521760167611944681116139,3763492480381408776077034000876,36749337333016075899375,2079965361398698948907810525680,2476177510334501825987165655537,114094019058,302259497341767517918794227,24339961177119318538449306784010741,24015571418791378817272311907095031,24015403004543193405155310282772984,3723878399419406482655862362617,372366714822651027402134010,13203369744852706074891194406604502892131127804,116241764861,19960278086147424687431964559610367]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1371155253366594806417493359040596972940489816662505260786984845148188622422643938682324049463146786835711558435253522166742056815103289548323527559219216372419417505677918592937468713894692716414266956669269380610975791768743820703864105041813282195253341011924192441232925933395344727763966176094584421900508499816691878958829920911884800459450457212839223432365249761602183145380033717894945766674998955366581882254890729608056951692384369596886178344648787519228755597265860448898247652746903712212853917763173872050897689740455881064528510159994061650519856013512482491315812016863078077392314361301758626359875695949575888435581450429129580345567114587760240094563006489960744509357138950804261442233851905147317331145103093941529829379906145355523197123004494487806472849615859738848290538624378265366839765313655726203981516204052023126629665410785846689370773269164083644957393779749324993808601269497734820257801683959321082935007322667800781474761315282421086182324013748146769306738130554576163879344783800952465708403587612955524192216433102221839751712451443079662697726760690462643467203068321602831464335598375407857233151239280807665270132802127361931191090390723969789256342738776765377265487462012586506711949502262458976144716876853676870654753579222969967441900017758290160977480018348015989798161588310129463544217319560069842637756901013143492703778130351990940093673361613775332090674488195421880327540319753116405109917217417525151491370687077720874292131507833016641028908311014171521286874467278869839307595825658388248556982438549162807961893456966799422993710690145902598185566183722084975459692376292967072471776869480837964183132713316704799842529946070378780013330532056241854957868025426752272266169277380286476504316871277899228738854897326428180607769366107674467185665136484210815448528189116176124513462467557885080505846972321998170214901647520581594418093558043736165445277053375464850118174213141935288743334870767838533180314168887591813194726331795213019738356920430761661565233322304209281341438961367987021809618772863420673898839176969074955568187300954594675721936113142975879614801189006725703105244579985550630097065048927770218588297366782997574184382928144050669975908302304994295966459526663861781619821216925587299303611087988735151041255790326733696646927249033838557407611484556762094546557967864342960139873935019753344235455042658702534326660881280847723954873450565543875063368273917128958106911989636645561696991998777758920148680560306856030921082222737852668345279109194140586480831153484857359364397168076424350190593381675417881923129719271210689613403620737776687282842515285062920726577010622697830833430611201398752050270829569795205700298484178736594045613931321905542023245143526152294133406625396706330491292508523841994331991909181595191902639282377381924899839786706134156094621434323156959002200335836378324000057517359477467101654079802459254302262904210583679717697923184377402324439899939529158353586531240551884264021588294648514861134114053516690253423196664278883702506136489563145490087896862149119751146187758569010639988457424394050224843666841308714396210549175545865734757227885982742372562148814821769448201640792173638019870558037324473742054451733305745019830504378179021867758670172851141618768369579378056147626457587190426026398297069583789744768416929978571184719683416712379095763562225052148326301817550419456183717344688410301417864648220858962464615999963801971033030423952499143961100983575390422489306895781323175655988736038846386911359330290342478093243947264785571285682905822400781608277532514959715613645399194846252333041017223260005428752836161968349552250500763340596245136000317510379363781209078209229808574305548343688989791708055139709696365087259449923120242850900760575682983238114014050668232473586662925408220440364130312828480993070453189280300276513602379494220057335602534757703538022437363848954014134849773171158368296138641637772417904365490316274757661851908811066873323430136907514494824190282969061875550937340615841797294630526150979470935692993885259510966540015870459271887894781192629243689171773559230163836479235134962219213733349049606493343159043564068740734155920238753546654226998485075879699547979300281146097468743848676040811223954092250019341871706600106835742544962790163421477256552092007893965997058)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [163514598081719703039442622885966909952,34831632655246777520642,3050424501049698372594478256644,111949287941,2466271563903663596975080739334,1246944813012393125806699218289617168830989,285340734711801393967174159,696981372074324490308988527741520248082968,84416120145519756447639098199015985691,3723878399124258614864468775459,32470161148251430588965,454574999821002989960434215,3783299521304906568672933286441,696981374102783361978372380764608531010091,29938104371886057809117016161915442,696978714916565614411619260651752140182069,277154422952952319776017004200585204285,250569863037254002317940862994978312766,114096771647,84416120135592052156078966266611765824,2436495720376259463439580762690,19959772940113096557003625862894148,28337117550869238256198,302267467254038449236808264,2476109802223759500190170059337,166172485690399667443894345174160052812,3773371812585659403318149386829,1361288325845743537990507529104133618471502,23909772878986988360271,32321614270791040504401,297431911243254763545629266,3773395996563116707419159269971,3763492480676610709047746138708,32026394321216353145430,459410703171527897864082010,276872350151616307126080094,680637185043761743939122031412482794525279,30506011840789780536690616122511968,2466254643221995685269370573412,2515763782460643948986347033190,2515764992124333326563903804007,2515783127635229254868411617896,2377133843235266664079709704809,278084522940520851268702826,2218658173032152683010557219435,2387030109256474025168583266924,2466258271770738362762127217261,170161387157173928150219507070226403951,170161387127454901184551946952273564272,2466254643222374073399976661618,3763492480381408751883483222644,33945143970446965805685,34535439789602838221430,29517817271173190390391,31583672463447323906680,29517817253581004345978,30108185121534821667451,302259202175839138057458300,360275538129070279925764733,355439244482743809409618559,272040779628476411782599296,406215605402765844656951937,406215605402765844655116930,253902021276796855387787907,279289906697023172663087748,1257898213499540007081870234245,1257898213499503969488221246086,3723878398533908715125376586375,3763492480381408787059264885384,3723878398533908730530352501385,30911660032861337989466484223644298,35049271596843900279592537636475531,84415795567524424396280674722102874764,696981374102595161235098419262847787504269,493257378863210619048628878,4120007117861997082942353642127,4090301392622498481251604566675,4209138803052015969734732485269,4209143638755366494641562391191,4248735956100614165207198208665,4248752881947676631531862561435,113023029916,475112864947218479671546526,475123491568991181428036256,106579530401,282920816586847326348251810,282920816586847324200768163,282920816586847320442671780,282920816586847328495735461,282920816586847322590155430,282920816586847323127026343,282920816586847330643219112,30255578934535570723498,34682797512225863111339,28337333750042583896750,28337045488880106607281,28337333719256258319028,32470161148247404024503,20284796639806441709977091107197627,1257898213499720155471990952637,295012731564541987458781886,2436534410725430145565474788032,3819512132756705986,2416735833167861145145346495171,2387034944959824541287104647881,2317670402747001198388252250826,3773396000105323926129932505803,302267467019816075650634447,2416735833167915194939288752848,2416739461273719753907621892819,2476177510334501916162689405652,264782796933714012697236183,34978161647371867460312,295012731564508993519981273,411048357058066173695496925,18093969492134259008233877681738462,166173297343346817027320409715485774559,160190797717480926928280161294508757731,277154422952952319775224271699651990247,75729799970727545523862041316817633639645209935001110085571327,279811905220486822755186768686405522177,696978715322273223973710376501422668944131,28883389355890008650011861386040069,102285611783,24015403004543045831202720606360329,9813373361076569128997942608776530818282558218,24015571418791378763220315990954770,460609592719251970575700755,4159633292952730481638818845460,244588337076039802588686110220977738517,2436545287220307378776486646550,2387020430027524740010880668439,28337567983399742739225,36306615475246240863004,82955768605,4209129124560900398920000541470,95841587999,3060328028448395935792596390688,37783526057994817868578,317309547632615659758158690172641915485339541842367271,3763492480381246525530747343659,309522645611320897482625846,380168002392596665094567311982422365111180523290694461,4107742508908417854,295011108088942715088802624,2228552016921805903403476980546,2218658173031756291474678879043,2139420334093258523610740036420,696982703249649489134464017534816590238533,291386101679666081696846664,295012731672674566862410569,32911838036754411623243,295010370201160965587342158,85080409585200949090504828480282989399,19554590255808859397610801856680793,1350403942564537833399225782042702287704924,259945322155253498645156701,164178806342241250217923298087833441119,1361255759516408360197053730528824851632994,15578742729772703643040896451089254,36455018197933184127848,298634195694498312483771242,2436495720228595419067758449515,277154422952952319775224271699652514669,297428959638095568348844912,302259202175839141010314100,2535592586705766480249178592117,85080409585228759254296400410623382394,276876482834883922386097021,28042438110221288936319,27156489905753658495874,227305653569578170133058435,1361289658887129440048280389664088835232647,31879811277092125315977,33208084954392925541261,85080734113695610434880810926968804240,264782796933714014039348114,285340734711810198651147155,85080734133484510092530887390011888534,85080734113695610434880810926969328537,259947093583189105867264923,2436561009897618968197820126109,276876482852898333780480926,1393965405119936693077053932990426079302561,30992789678531565876414268742538146,29856974740725743986936139279143843,24339961226686310250395827815453604,1238086335986491268133580739493,2515764992124459475741108605863,1393962083753946968701547716488887103656874,34093618750726335108012,4143813095423579053,273244834714925284021343150,3763492480676610735434146157487,3050356800613450082206221505456,3050424501049698372593137062834,2218658173032098639815028773811,3050424501049698372587767829428,1065681701128784267321395332142932783121537472054203327,24989077562165678022353925388407744,3423140386208715716,309521759915285021760066502,85080571794990405781694210867874370507,10323273131373531958878941419881065943535282471914682127314,2278081712621519810338830160851,2466267943767591090154230518741,309521759573011450078991318,222466703393909317098968024,74445774203715787254945616538280203225,2416716488878863553430177354715,2535609513438380730910772794332,32617663014660034663389,35273309543754053522398,67798741600669224645452894423341994976,257528946742000473762337762,274454203490631046900323300,303470489268775985860318182,3525804365175551058874964513769,2227012519653604516969650643044061765899242,10142413177601617588666006243120110,36602664199287515419632,232136189759849295519192049,19797493857452180447155474391045109,85080896432393560500852723380489982966,696981374102832885625458337764288428250103,37634781048553328579576,3050435381382074904257051628537,36749337333015270102010,1901671769201714720458137408508,44214974365898902536844484252674918008472383722494,2416735833167915194939288622079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 7774369502965930076231875233146361387401713456948018923797484619110886364318023268110198788009266650597951480862170885709167469970795967951321354928420677355619599983719571941157222429540392342273993127124720761537355557462286762511538060630026379309577494583851159439590392360120485680113278264377993869941689961462327402419447950757141172043690840478134570097591162838977130723132857573790619100713592335906998804916376314377387938195110061512822702560539591137424974849720706213845499719498932957813304281970065559438840925367194866284482072477295080782493060443450987247013230834518220688644689029299078637767253409201170555047313410805888326685635109553946759586811393266010885041751475355505014850543767551073159937976008441337220143838267988707208372476600271752840869796731267147812506648561834355825855272962418118069222159879330898309925935189002508842911685496899445263185353512085752829506283161105089296412296436754734833330743411174999929825417964467740668065877167013885160759719562148788718684842001412719760981762014806686583515873610495828229988594408167332677129737418735614162792205146183634753053007262124992767321915624354131082806749837246737625286016126490343349559993604649845851642458223579775028772321926570855687945055611030808921382070164536823621545608884817813685744666393393314715252562071808836945455256780219326401953048535511061381608786363231569098709563991974353885660189795730246866104984251433288766271300039077700890532266560481050931608865368293863894242846839522064829463631567492442393277642044391744193108501708102242035267156360809344053831501681242001191124142856875104536312040372788607984319859394431014951632904571638835988874536567834577483090012188540484458159700845131442072429794607424707244288905769946398347841455212236158798593808738608402132293977559251375236262065045286511676162943317387347487089679072546012335512308716515308721451804591000504705126398943623408979289905220740973819533801222693993438750280953558778726346163212194998336597419998996388938193606733488162321275908446806332837435305046383743423001030214726074586249703069626516173686678057635095709607054951066644765073716801054344207538235119161232505937123810967676181738212361306696702960467192344567453683309313533151669909808248747280364410160627721983887867105074884929100632358547937097010650871301166924541206296057602310394959502047612312995466357629248395829786789427951157073837115022359127345916540190065623168047009825695371199399402540543442285773917893948859419949042658090659838146549269718048945003280841136124498058326700992436036006338424163518431414099287842943385530356603200879453854458893937838233390179925216509401075859643680641669098274085594128457003522763899084239161540899744627106714862923033415367231017121650842118461852787702970889097814063932150260296075634713931873844891180502689342126719468667284276950308261016147683556111492086616203868574644082943046792099139350314061919978966029842424839583004265686982697191905746987471119166911122394751148806359323586259657202149022492916858359354013706448955593585871464656047898841361930266839231424999007450038484351506612271716756779575489428818494566765863876562721274605824674966561661322746186160857413722940478472822025997012871047993054520560282854419782721673125803292913194847410452956975659473244578952239200001967901569813070872075592384966822521185407426253310190006284684038676348054565602020492461514382516606288665577729129929746725336258470699535393972447726964847920901994542695555497235466860318772501563039890387574568987374389737114330772579742725954513244001415423042814567843430688823581353995547155016086636543966726343720356839257387781322768816505480407303979854414451484969194810823187675905074222474767170490723201427037431461025110429338779019771218711923896870228253463162724553643442958737775898750300984245141522661248252)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2535609513438380717724418380800,309521760131583148199023619,3050387024349290319090063021060,20771713134087214659384079620969481,36306507388855183971344,1393962083753946968701547770598058430043155,309521760131563365848552468,166173459731331928607828339608989144087,2436557382677474330519436203032,2436557382677474330521583981593,1938474340153056681988588876679491552416795,3819512132757787676,2535592584787124941598610723870,297423794045288006176936991,2466271568626570575564973413410,302264220284781517201019939,2476164203737996141722784830500,2466258269556732706572237542439,302267762492004611255800872,35049241881443712377145271124759593,2515783127635283298063940064298,2228552016921805903403476587564,30830500685096632955841576960922669,295010370201167567222084655,85080896432399606901774991719746802741,227304768017763046341252151,3723878398533872664338930373689,264782501767774641478079547,232140323415804269529699388,24015373314535170207209913720804414,247858867972308196580267072,24988770503469386293974805406061636,1355847134777367443422545915224913008923717,1260165177169609706096111527340017896493736958324053063,3644650234838800546445638767689,19797899940475415060339222150616142,2317695794468947829082900403282,34481304688683962324103680413307987,24339961177119318538453712347698260,3723878398533872664346716017750,33797822254624552359000,276871759909884328860095577,1851292943533957138917554248952940975527007,295005647150023189973275745,162184396411408589521477366148541584483,308303831273907885884478567,20284826335851861729320266833138793,924931777783629687219590047155542843048823326352020605,1197921552703522944816744157863328855626880,22717170333583424771511195684869250,247857539806734889492550788,27585225980556892053241351174395013,3882326258719940343936451810439,37192960029470452225161,3050406367162404153155515978890,232141061844209301687637133,290177470341320526220236014,11062509097488693951017125307846814380531062043,33945143977044304172352,11419370059209180705282764206051896842902312317,3060255481682175350000681489795,170161873895341973368088050569901512077,11419293825992863719569086209005215171500578261,1393966067056379186639482854769485607343588,307095494705145346359563749,307103759981406271502816742,232137076789023220387845609,4594082886394811883,281713661888850952840025581,37783417916627104863726,37783417958408547636719,2387032527107716926675613652466,1901671767873459075158502282739,37634745028553745962484,19960278086147424687383575307228661,276876482798848542256010742,20041358196074371364461795717682679,151133585935835589569189368,459410555597586292834473465,257532193801309606060922363,309522645611327484350404092,309522645521233511772427773,279289021235282238562309630,264782796915679820830971391]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4795399960344669625552437827486039785823035570667819096563280166269922619152794557671611349385727395951393695858004955291201584531033766751642908158938553251257300608176509037767920676426863881027856449463058934113233279739791148203893212133208938170693143850895745001801295503414312154439552493505034597959628000436529152328400025222084939947049510941322777955099923934682110598286394314996363311065028270214140478827409989343727851161666398926585660124747603673405076192686181507328950399110033449875494967159934778447791506746662700379532842381019779568442958343285276693537443748635810490457772791854627212592254266190350497368945468076129404872230821180075668433275753365744749908582904764758311302375620210607944121189563222519187191132968434652135800126664160632308163632028498218676871061248560640004394970297876681062778810604489182495579099900969251805620297773614882207158816024965344537810571593277455628993976891752064822393165216752963892321287111951650200173386038804599810973372723319714233901366791058863374077717719920803136005142607493422606343247106477341581249749812505546125553764417556586747948897752017767535151544058445062265195555892615076831368526272448798588447754160835283862668845054688847966028099267031185061104834160681406516458617054686575810548641142866416941949843654356946960496169000356827809981635982788097020346313348084417765395494254566246835018791644300595179217562549332226960598535635952209690987279099366558366289291436767200506852829303361608349877275815425015108541018809783676674375982353870504485449453607198638074302853819912723240796594734152476817690307913925834336395676406957302127582857675353947826683080561903488003115731267993074024862267869871251664172618335662602025270346349997056788592395496678922522059480468786434293009914410746865469249568507174205861942540671572344606147976788882809098183125417740709150421706668887024016748266444586092178685813277134048964993340215519077293342828707454787577484034567673800260001066011888002069969243340551315412516963245368813509608179977790558597762854406527838112002183102569620754714443440576194015441316428666938878422221386439064873051643696913124357057600796404413010822718952304016093034956392494192871175530677051950490171338951134966857484130805400555948739951204339229777130440345968275817584005573574501308812010220908761673070698911767869366975663655319067241058163628851414479156500756050624888600143498710235562489341937020508598406319660278669081486587976616392621272625329525440472353398944533153479100591955359249621397631924699346246402314036218319055453019085285969573325848326971980687135695424386302643382840307325221832586691140677552452058138798423249714662356517361685584510359007377333138864899055335194642264053779631581841702069353552168736372858620413162680673739975603885132494446435777050254338069889483675026243518219590289763022214641631500812119556008424060467290616809087670765574985815086982688065272554399217813817286510126370761975227129441252562294591238795272205125520940162072217776885944732593637847967550307236002115261814963655465229019438557950521709942388593759715738118177682274197350654795696807356433490975201074184052672110)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [454574999820965605759784448,411053227052551430178739715,2436495720228649453464509322756,2931588307957733810748174931461,3525804362961725590651708675590,170161387157184804940586969613832558087,162181394238419629127263435800323298825,2268167311384726566704895464971,3763488853161210071018967537165,3050387024349236258299932612110,146230658289004265724682195783146018319,1393956765868269497017710718872706927826448,10304702164988674459868046803375633,33832327020622881016240913838642708,10385792185693475230774514389128725,10385831800987052239343518724789783,20284846158609854566378692655388184,166172891338591740477356867314714220062,236630168396478300087043061359214990879,225987908146235002309253588375153841696,2476109802076023411418449384993,276871612173769171545462306,9317956058758073430759218042018397655946250032988809205296,2416744297419774144188359546417,92815345918631005173034147193842331874929313584691,2416735833167915199338140571190,276876482852902735050085943,2535602256193645803446979040824,2535592584787124932802786137661,29517817271176411780670,309521759915322405422929471,430393531643407235837728321,2476177510334213606610425714243,155537363669712743397447774189347935813,31288920899224704030281,309522645611292308568741454,232140322929415510847559247,17201464286141474253042658635290198,155536227854774942888634960038787552857,232139437827973541247882844,1901701993380420958878332622429,290175847027696876595222111,307095495515865831752832610,163512407106055497606972960848680130147,2476107384224510300542926132836,291385954105731089848112743,170161387176995472346557823917351769706,309521760077484977357624939,2535609513438380717723344639596,227305653569578170133157489,225993748123297664182642430146966754932,3050424501049698372592063321720,2436547711122496689609221281401,279811905220486822755186775288039216764,3842681952546502449131768649341,309521760077504764539868803,2079960525695456534581293454981,309521760167611957567559303,4278471909355921905637561996938,302264220266753909519619723,257528946850100063522166413,1257898213499792219662293145231,2387020430027470696815352223380,421298585929092998720465151525289088849348887366637016860915144342,461828554846766162560095906,2693850619857224027070871639716,309521759915375181712627366,3486193907448908450652113344168,17850382531872038398223483368838827,3783299521305122741461758973616,295010370147117773816501939,19797969284462789789188843414656693,3723878398533530359980925163190,1045415228786829455761797949068030960080569,4040868417629307667988055332539,3922026173857911161597739407036,3852701531657929866203388450493,3892315612915062035000160425662,3931929687973079256753804285631,4708143611087643188536600226204884147925507887962152703680,574732235051562886906487829796541768795130954147632834,1260188561508044655911585185355918483312165798616962756,18243686611517535381830027159321738590411757253,1045417887567339584087673761923824240170694,127614975214273275823576868114226681545,1045417888541014099398050326985730058032842,8564177683784798918624673400602329491743905487,232137519600972773173237456,308312980876996044913448657,8564145010695967387958122796378375657061816020,297423351251339651318585046,2466273990020326920764349257432,19960198792695831695346800077248218,2466271563903627561578576090843,162184315222353895374032518914072778462,11419364609377968146825804879554119413826328287,2179031998088632935745348802275,5709671416650001301324408101162603046240818918,3773381491076774974134491944692,299841940706057737695696642,299841940201654579430201092,162181394238416001906830512773964764936,85080734143402544896157597950016788233,10385831793732464303987615941826314,36749301304219057395471,301050276284162521898293010,5709682307680071542865517786882694772717393688,297422908529473087269967641,4107749086650341147,4107678717906163486,2436561008569273257502707357471,24015472387221949565587707439224609,31436548886215157978923,1393958760278249887178221021078019966637876,3783299521305122723869572929334,10750244244124115613556375569443665707565848376,8564145012689565923378682229689880355033716537,3763492480381156550302202992442,297423793973223808626890555,1350403942564537838235371818403174439130941,2436554964677522463775326410558,2535602251323164881062425794367,30830500685095894815801069962925889,2535592584787088897419703752514,33208012896797813872454,309522645052762382226626376,272037974534283957713114953,372358007833314454061356874,20771653705709708188312414103541579,17363723556930486205332934054909772,301054999191141112865396557,454574852247034997724976974,1267801733813949064304158611279,11419370061871612088750202452672352185745413968,3723877190198438989235613898577,10385792179652536075982462998845266,10385851615280202633383372511418195,20203696703488673520364641367889748,85080896432375420562882314983457560405,84415795567515961472821514555293177687,112909565666949860211867675157979405747067608569690,736403917659449070209781340338796135266901747587618651,20771653702081897117254876334659420,2466261898843615327814699456350,165506167989909960657036322374332454752,10304702135972683325216325318252386,297428516934256595875501923,2416686261453242189236016420708,2476177510334555939558418126693,301054999299234111460874087,270827720116710870238631784,1350391974319635105628897405015224504063851,29856974740725743986942751649830764,155536227854777360888154419647360276334,696982703330828668123036808334367241246576,85080409486188720408187519901994620789,217632033277260507711706998,1285060426521840917223159052494453521684347,706470171562447216413640861789610167044150202883643263,295011107998866309462497152,286547594045691218167338881,276871759909884330202273666,166173459780896683451999504693614679939,309521760131525973862291333,2416686262338794028548527789958,151546921076557315087465407751392008072,15416493386689754300513593473177483,307102579389785554091513740,81756933848534357692519516704634181556,166168672528053819742415013560416147384,5709671412662073895343855719628955127978792891,290170532059437488628078524,20203617475326897378009158395107269,165507384894864844945265952432606910408,1393924196049983499771500321558107864209355,2416730996874286876269943756748,70156806839923882990356278285335117566760517244877,85373291807730593356068049417017867971049097861900091798001614,309522645683363088960821200,34831578506489271326673,299849024472097779043276754,307100218206544119268906963,3819448341754451925,10385831803403281015463050269530072,200059199197423565285722829818145576926,193451303023440098016794591,2139403409131369572242070607840,287752387272158597237544929,36159041533654097795043,618748283204760743944977408462853621325039173721366730402313738213,5709671410667825758235521492866316734339258343,3723878398533872699523302987752,10304702164991035066639934303803369,10304702164989264179208858186848234,232139436386788674066749419,166833692223670461754691205219638843388,1350403942564537838235371818387785034733565,30506011848043778176238358417938430,276877220794718876200474623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3584901443452734562011724441499874434251195318019194900273857086817451984365584915685608497389416435084550007347377260674725726034726479309248781742378422400607357687524544467342887449577052241011614279834742262780570872481041210958401063072808068769999442958956838457847532839546605535568407691578590741165171903817238854067514892396632235510830823416783008153733842082959672958319076331677879022318531806100354132713518406367270074570650080050903661502887832354613027809360770918842599123243872278961307034220414173564846178149095375884291040993142629208144697688405980917759325557042249246823712254942505351483298521625469069549876906350367065240463103889743365907336087838299430332520443826617404855434785261647296387568105629243511425218548538361059170995004468320464524414079272506872795652390206696016510101277365193390830635250014738963298269619483582605681508615615302422599888345556145175258624693428715189054828424705818669745061641982002808246182010697817153393493229912182806771201058960109055960292434674474721470329808523215273983474828106414429025260278359211676016361540512927974180862324145507234536534733304963522250008172195342901019122346576274161050543717349123635506473448697024345424180706314059908533961781224119036951108801837644266987468971560712914001781217604075276771555269792512327748634414741906951490657510803704679093852871127231291088776533336168601609079361426849826531277801705067800583130693259748582202625006814969471823129737947971175652333849122919094166928831248428989395136939150733981794563066782686770423437449580216196544338298708758779206670840233990855989561681895524513554634098965962113749112282967667178751467868755788696812998811048027549596550609337368752271743270130408893689569721017982110507792343544008305226691234613935123466621773084824166255187133752586578573824420671012368905156628593161371333352437893947920436995758736333374039794271603969494133248963051818994507594231008071281235065522715658949677671276514066179089166620696237287808981863289809880995812650479776827358106737324428441882812302428618313356902517589110984786911922655001509107267280042013872950241448887260368235106273635544123509857967640547987809614357203614634003081306038317941204550455005436531700812807425967656872249409562797524873633580761403231155742031080428001568267085907789353943007467888273627598278846933183732337398740807711107502354135735680558453986496408396768589882566907089761894337439224178509703290088603824956997091708255973094909574340854495794452174979680451609565248070188888298688129881629461927738951304501740758801892510526905323034988119866906293249026554895359974813284503499437964017898687246388855443245774223101466175694257513142555801803263553977307157975740355531201994491065788271850939404903106231882786232478518419085304306702878622077772200648408158403616101874420034086627868286260498738615174564219672829738618758360825856554884223297641616718936106958357958889749963293459657675298160185702181695713494670925029845151799864123758981083347517437181259744476887500457804465101463187898525916227369924953053439108888023912679525506204976493270053845409288005440327092450953155710785418995786563023475587203679959062852834971326289900666609468266055774648008861537190897423219454823973325390564352622612041771484547676148503767121262280529691682178369356808651480632987079971863178926251704958526229424579754800563217438002118550345508512778354879153855809067727910281766256617192675497255580687798762818388131024015180687185180309781193267469200186658817712278812165889580653394051979385002726828702881843498902116498781635334895901756201380787017006266056445214487898055546599847655424672038145821353809797469716980146667331261537773392123910848324500960645675644105420269062708656340859140875013277108270298523906002042892061425302061515023263911213051130714695377748461511642714368718444090255262529372512664548036954)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [297423793991242609478178816,276871612317917347922941964,2476164204180808097878546814989,3525789855851890149130914535440,232137075798055372184131607,766340949726834124133332590199323116649983029978372144,1361291649078012085359843089529713775876146,32026880723170248693853,421299389520735725034160823544304525343885653466064839766490224736,163512407106055497607063043837954627701,232135009168210983774361755,1393966071032137519333463370980119157938333,309522645521136743473453215,33832327020621847998572786104047777,19797890041791246993900453969008802,1045430516937328992898775567413175307901094,19960278077684648135623458087245991,3723877190198438969443599292586,279289906697023172663285932,155536227854774942888544888046240143533,3723878399419406447471489751220,2228539928253491229706305444028,301050276248127125394167999,309522645665370679878850753,37783526022810445781187,10304702164989264791711600574503113,309518217960358054099687627,20771653642838923983805648532936908,37783417923224175548622,1045472393785781681186578877195928138160338,32765363096623896238292,696978715322273208254870365990496103864535,2179031998089119331102979889368,1045421876955287060257887169609598313634016,33832327020622881016240913838119137,2337507670653596796545680414948,85080734143383199721572292067951679717,2416735833167969238120587761895,11419337388782212660513435393525001985913264361,34156647478486546852604745595623658,10304702164991034832428563350657264,37634745028553745438961,696981374102783361977044017006524458637555,2535592584787124932801980831988,37192960029470448064757,275659882268902548737267958,217631442927400348351371511,34535439787401395214584,275661653156333624854223097,232139881090491989481658618,30107680711777067636987,166172485690399667443894345171471866109,166172891338591740477356867312026032382,479971885738901276459145472,70157743536567735218077127660710665136124384057601,2227012525820011643289798237221891917781251,151546921036939606610116493107076176135,706470171562447216413640861789610166972085984663345416,34978161645170424453385,165507384894864844945265943636241455370,217631442927400352914774284,15416493386690197022331776322148621,10973240797101630572086985925539460442811177230,1355848463355920025909220346241205811976463,2525695109101831875173613771025,2466273990020272877568820812058,295009336624980509334477085,15577900838654786720336648629000478,127614488228432588200027145251523270943,1128489725072759962748196796578208038122426747088345379,479971886423562783526230308,493270070511390095652690213,478762960676014545556216102,470300479938712141333272871,475136183217170658032097576,70156806872600960560668558248050161642419811588394,18778272889674375294321554681001848232334661931,15577940457572337426774320805452076,127615705291866770207005682755231717678,15577940472081513693895267054524719,1682483638330546918688232574334658287540529,16949611782730574608389738698751146636236429622,127614163808926223946007111551636609336,3882412094814658515212719921465,127616192158830149749253019072460200251,127615705321573701272928588130626443581,9220067906450640319957992560607993920520423635627527280959,1272161182876387139500201484814552190291458146564479297,8564183137609780633004905094772063483963676995,127613190015554160474871156413774829893,8337350470526535882881174801407663402646666193968625228103,137394892213579680765580949833655298956503653587273,2416734624242149630103517403467,34535439787402737391948,6277844119766943879132013290546989719273704148294956259712,51426725805370768604212754770041573854107991639218776467347858,6277844108074752369076025210768253329766999319963111823854,6277844108074752369076025210778156850081282362162304817654,46004119075615240580416800593418405169971983108553443068254719]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 352153632784361320035702414669425750574190464384924023380832913157566681230819282908776265324152800111319285538816390063853441556566249248274478387181935481909181494492300210126214875726092485903316314591367599335005573460959568766555766017237437932766424893022725385184466797747989195176415953965089285318587531665915223059927693964677577060447384070190267458931021622689394674592356954763465039432105017809014201646794463231854502875438321519081113013486726358773196246144025451409914389427861970122079048630294168440974485161640160172113048594876256054111142477951934107255586150784215474928554022088057516816510528130728958658532060678240154746336610960300114962773475730077447003546759691139311083649096576368978666850784005982824045445759817362247674338458979417911142281087769512741236613072216634948537400436941255667437554103249150803041035449404838995442754114070919263226402247977146455603923837294459096234978888449110896509859286964248367548412683863967933437303235181120302731649120002528538765744604044705964579987679097638105191633333905215126957812948659662670962795601470263584700131503782828113085703865357018015007749764499961374980374110470686380322682977062616146649707810787432983965564145358200404467511059437226403733097549778811109550707110050286849511444611619651679985522337955546258936568955445575009944231146831359921224377050181305229542481182106039837624910427119483584836280459053765177550499297499460996626478976401560367052530606078382237921665331673565178603113721581033305712710944798174720434911558752478543034939742711551790556594886614915040580670349301563260713353789002337416618111875366806178386235277693152556593924258790505646558304854060987114776027984989900442637687382128079481788938567817281974295397933710019708371326601155544257709352442872848126413626229589447809362285103619289098525677186256252537868610452223898396094572222509229631947830023350020805860635872492525859963506571366255453251824575344015189079640489744353527671559332819174603335170156559123525269144776347653304650929038069487793968902402698178347295411488936030600012421400862843120744049305797638662344439347321577616495848340352894686555422672282845533293048810540030799078821297222094812228794132287057385571114849067244756766537719115983979397408960883564535263634898031725537418805358402785599328979791855103620455134596470055707424912862771198206100537296985033855635731082775919108328634427856836299199565408351678505905463532855274654767642643321790425895663364607160533866907955530432753703340043180922170951890090087894703793896737469628697344055029105852099184290524964531677569849376042152269152761307682541472692591972293950849821153045269683168245246049605088234127952059005533640868819208710798090882001750109384311799908402601118419170201957529894788390585747137714952986848734573386281812733760152662180398196016064747188209767410391601638234816421909338184051385064065367748328658053097224889276240776685736101863590367295285548260655263215310666583513915522752006972384852707593654531366692359705227253694953246831133561017591137192112171948615135608498376093471557149763600481757274062212526608020569583331254211796377438991508504328498644058903393052082523550371429012031281097313886096551491823420514554403969718819491364226946)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [287758586387105632583096842,93544669299027679888627526033890797534316074408459,127614488287874265662590552745855293969,85080896432399606900838214405924559386,15578752663519705263419154455599643,170161387038323221750367610713436854816,2387025271191850134064002112034,1393961414758393939433927691444774626138659,3050356800613450082207563684390,2099763938070932324591596902951,17769292516004859024898828516989481,2535592586705766480248910158378,2535602258554919147658795325996,170161387127454904431341037914886773298,170161387127415005894634888052086938182,7258473613045596479436136833826240030511427617258768308810,19797889998264751588655474400467531,309521760167592153471818320,3451189148037917379827545238545541932453769802695270732215053015718484,33945864616762796939864,2466261898843615327806377957977,2387027691404438459362821806682,302267762221753456221330011,276876482852898336198138460,276876482906941517497277021,301058836402119036642302558,284125610047548080298367583,3763488853160849721467804195424,1238086333625758402057611090529,2971207224918288568648252922466,10385792173607021534202577307343459,20203538195173783657722684865157732,24421288964529243737228144368982631,19960010633063415109118804873714280,1393962083591578693910183804891782958815849,20203548137384151657264068176779882,421298987786077979595891038038898533776936619913892043929930734187,165507384894864844945265943631678052973,10973240797101630611707111811769702385456683630,1260188560972755987760609849129765218289832217084205683,301058836456188620181379702,18733306608603552102379056019385526891674475127,680641837828663489052670360903226650925688,39881383658228796870613430416479361657,3050356800170584100454366059131,5621570167838705994524477375286971466273866149899249882937928431999618,4248752881947676631532667869828,301055737060904061247462021,169492148215240293500552862530090834566,137389718092242484092017103567390354824718275877512,139216595133461594868590993460864857041003139275424,127615056284466384419475021818585291426,13203641920893782702312004390577990345501219495,3783299521305122719464814516905,2109681964609462905016877587114,232140471170105378160515756,33945864616762796939951,430394269459054414750063280,276872350151616307126082226,36750364191117461691060,20040922394031845721925721826269879,36454369591613561248441,298632424716995250533341882,28272141500726619175547250594298900328700467704001820229069059132851264205,309521760077504773130820302,301056327482821820817906383,34536232493511633541843,1393966071031771084245983973917063255169759,1393966071681293468894088221052821515016929,170161387127454905612310980793280240365,301058098604442271745055472,2317690958323325861345359829745,86239034614556544972368269261427022335432602327795,170161387157184810844229640143780190966,2535592584787124941598073854712,2971186667128732985179490130683,162184396074659886977672723665241774847,301056475002731210129545985,257528946850093461888998146,7356553321449185256681864064077077562549596188938164935430,272037975092747905303878410,1938474340558784110688535874320283033803533,70159126324348779324917061170803514358843705170703,18580588900150335834263516910230291,137389718092242484092106246130551657056137423133463,295005647258146966304594712,19798018800855435240626029580000026,36749301304219056872219,2466271571725911845522662103837,20203726411631174452483617416289056,2773112635984218767575747271458,301056917940763960295824164,301056475002685020172196645,170161387176995478250344712992152623910,1393966071681323238697856935936217258662700,20771653702081897495618820637727650,1045430516531611470137142120123205565815716,138851219713233850817270184896854463065119178759080,270832296386564773354937257,88066000864200967174638622512568631867370104069050,291386101679666081696848828,1393956766030548583309242237247358872067009,93545516749123960473783216787849167917001724959683,302259497341767511475592133,282921849910760229281209287,20771653709336485052612970624850889,297423793991242603572075466,301056475146855194298424267,170161873994417072833943271585253170125,142243623378374543142021697936866417614,19148892559436278196900187464539089,20041288866599567319883642073783250,278086146560290307428064211,137394892213579681252556919636943135877037246159828,9318494850471194658385760807124979256430819651774373764059,22068024277871707647563658317732829,170159845505865075984241350947532446686,3050424504739119251528302042080,284125167235591924536384482,155538256353257062767124030805512297443,232137667174925385668238308,153831611512212483059931071643704397849992991775730,1125538957013644744832531775038627776122556255750986740,10884010597707704462624614044140369514736917503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 39387854933839554861883106891019237761200395720123683793022256440146243538135756276537843221741664220192936483819735987277259939344838521179156437331271667646485676076258768282741541843950536824566631207055637314460232697804278626453991802131372132789507865412438794965184953829072088295941003498550039882118116798876798910874723953009932752624632632519565778591939742061033198954055857373162167270093160119669581435559307307179742187712503661188001747152037157160511406870440764302048788016884734803009294312617114767777915828389138768623553573841255998519060808408997656118283649408251978348324169428195708557948252911778201325745211428718707746566366957371184609063542980753268966912653360438475019917425206769592155543197347096960894571257061733534030973042070679701268011765149871799870796385468216718206728815639298152379522551574104250801848266523318681470414173731037394166824301162043662918430291888671272411826273932395908551894177148744694737674996717830527139393113491972897296930183512306556500697157335970119522400526350057763273234237730231668769151240827586879944241704878667595685997029561367537008208632240515245755165775049517348042443568124751886221328393210393975687428054716441372417928020501732266656095740766275272259328398900443022764208368194402963264779378632749623883947775138985280075337872033621524831708695761293956006225574009170829843321183881504245720031005514958228208492771740856627173409379399927742985154583178940664049093557414839130306933451339103857803658803127218771760093894061589085743540440015179655256410962208619899086984070088685797739132636200981529169042593205644606460780042131459766820550583198015624323287094230632837908643221448574927916190051049667807823958272028074705441127567098581819157039633763347577551612889265633768287887903992979146843439060150081643451909937729841891799079115815887673965818475228539318388223104584767389734828971651348692467780479940362359052753627193999561166584275430867038283736626143121293538245769777817056534373970785740070031801684523780646557326321171670346320343489196563894233933180534876366518446747119369212379784151614727103823450274803759563208043135725488655074675304304344819751500895627926269889673757157489538891171695719071092839648123220753773863120669180373076392698839166502900585322169104743869372552865632683510242805478719613652952029945586587821716531287959931240859311485360649744373839784878019049414684760221331059144648619467112162883488307889887641433987231046570072472181984969451506801856432757843985677744146247032679739916781053803785277353396422990309005173079308949487646738045956862815208361529535507107141946572397149857942919818186580360431017129228369386386029397454543895272446345275182069951874713167214303407943175634242557837710496764850045832751310725590106848329227618908814209384130784856649040824262129999505714042183075104905197183099262206598265048271343389488458105351267235917483238973684662676895691977012071948982673260412575766785884178497259152430072249975920082113834268759990666104501238187727338380240798612371202082304551055072760630299124194739555705944589779948469112379381205327210596755621179480396522613209424169710717522653184099824553855439329537138766416151372195413754622772403940305640430518902365965567334160958985965377141747472692940386755366325548176422261454565532835097123809053884168263813177988788129367511775329853246384)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [152214456147506049216739146477110041601,1393962083591657975272223380819492516928516,152877447344653870125252154416424819717,162184477570773288781391506868415765511,2109681967413458076209518746635,170161386642136465275227773209457728524,257532193476997654453525517,152370109874884238597837798885914969079701515836441,2476164203737996115334505765914,421287737797597336404729643379135434757140133052273261707841543200,421287737797597336404729643379135434677886581472393466422909770791,2270491568369928554535625028106082283461681,1366726199848377120250318494031966680128562,2268138293475400806665931463734,51428246163668504149448301158096407010974652399311486148975712,1393962083348110550504439881349146539891835,1393962083348110550503848540472776037145729,20771653705711036353835141508898002,6277847119135284946582306071818053102119966519708806847937,51428246223549516259861758854428997313445013427458591304228349,160190554417746939570078946284107996671]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 572705252358561133847966504908163715249750294296611400202671903694294456326144682480621944394345131336581710578282037165052658771994920789939894444737515389963889302530865364780306998022864467623808346308097703447231826001449593831025593092463968134515701586886947460774359570763179595519912890823644074331484482838059170019586516736694122109402393081097234387074240027450796437656128204353429445049947832281994908864999588627179003386636800655573589278441400619671343269057754817160436192051014492501417374823527120429610065970542384770068051816443239970840807550015660286625132290189428674900994648897283355717913059153217924793228549431082105935048481700802005094556907409605446877266082817026253711581306895804392785177163595464785938597252967722566669925635025641931602992245748646629248974911643838226022132381937737781093079367569853042144278314100887547904307249347671454186339772435256279730320228440207518479401368281062025057411961166551989831045969707329334980585993021282084460276550791727065651506705584532689427183055628429970383948806967095152743260912597767696140249373353035366477717095986072250695324012607786264250252323257394255636794173571519804288452946634786272443742654744545993856688501264053566245255710349457399880797645215466442326059756531087014028694285246301560810237409179222000262267354197583788852254963744489666774599338174411637517541437437297714352267404988197228617047044198309020933096013820890054472645144222601390977323221052816733660807914108334553528279627942058697757389774697242752100415278659784007069245855490491886068496633317201466698535526876848196024448575140846907669200244448302396245997864126846063053145242040796589364414856332732229643400945493397161228700550121946869404079233124378929319424059154124695439457170688070895429558042712322883934869609048705080080409586129727271212838362502006538242950114265172749885583932183062952186546854312115476096057619393811626395455495822579418795448169016403231685276613645786187434284339667345176217882669744795840649247430481901310248600727563004469542262041070356922726596390596320190807207370163324021288152701040383016936332369055388212003638462389378588865908985264414198353064840470920807416909685603833963603672083151694030090697840257275132780836394946527878113385891819045367658642692687183925940186578546471356607328863349663409902719792515079301202410455911407462709834122936479715273370522933493659945562938688645848188497699390912225827854356980017447812554610481313179021076590605009793547202601381364640925710886940243112230355388713264464203896323972892770329622392881926314590428490112245123109743713069445850855149925437503955255059442241130326384807821375544658749094158013208553703229714976809924429871783440389774196135361421680572770269166729470849390532063029358050052009774371994629873449072754198530709726292682509482947744966839278198838543232)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3763492480381408793662777597494,1140462346842608420701363987633647313319618223163612727,282921259470834682499702328,691536856232048327217488581724272520568378,2416744297419774144188091244091,10304702164989707567612562447834686,10304702155311216668300309454003777,85080896432379053391773967959612071492,308303831273912283930992203,696981374021673524558879597248357961178702,33131591086631368530602970166115085391842238066434168122051603794486238803,2416744297419774144186209967702,153836785633552338595481368313203176173589721554520,1188395224249281626241258257334021889436681607729946206,162181394238423255904470058318042242655,8564183137609780959860970608509609967591661157,257529536695491077269888614,1045432511915256464826778638727484030099048,236630168525242201011784164345737682537,272039156062756743654940266,37192905966452840242795,288967954928503244934094446,20771544757314844211635815912054383,301056917940715560309366384,308311358410205264472972913,308311358338147670435044978,766338758946249089618397888306484708586158747773345397,272039155828466208938663542,19229883503820584066838328513830519,2327604146206774641489642266232,170161873419968162431595568488920391289,1393952113245696334029663315037698903776890,149553728159588038252840287593671171712,232130434375680703805562497,2287990064949570415098832363138,20771713063960809682045636934901380,152213888160808981061033581854731542149,1393966067056379186639483052989438373142150,170159439827960020023246919553620385415,286549217611371267902938760,86238945395231562683280108851854812062137321954953,301056917670499582667136650,165508683375174589669098846564892286603,18824344281917986357102609252228748,281713514260855157166186126,1267796896192209237516976692883,285340734711847585269063316,162184396351992309980552058704588971673,2060125676673878196547737525914,36750094003724708781726,1339502943121999288230386997679191204732575,10170185273614366760403009935417842512392658593,29856974740725743968921741038100145,1355837161997308678239088634889386070122162,2069063686151285674116052659822456345730741,20771653705709264871911314071494328,1219712916790592719588765359181603856686803,93547211605759048801142002520789630616087311982317,1339484334579164754339614671350372730150643,1241477690801010660365193401130675263020789,93547479525041608337676404373467805082162679815960,93547479318149929249745818587736043763647607250818,93547479214701431168619688860151192744451609370519,90623271351307884508756814793722583771283991961519,93547479323594447120480834003150037482555898634196,1361291652891471547695091394976155716034517,93547479214701431168619700949408902396425383747550,93547479214701431168619671930465766257758188117983,6277865081356586083012800366786623266492626789218985713635,231612340889234110328706368929389359580310763276843260034592333327557113192446,50222846515959535113293792394290337503838056459430044669583359]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 7950708246117342715874217969214993388942650031160432064453686882471749777433533997622541021921807863577177591088874730006673136252265860016805854272318383598086463572854910876535194202750242403892232339752298860682077586876268155597604336128234460753429396197808462941084152888909072310246282869788011017710106732940165933987118933425544745713783120961924080144258622961359451810915569749641836659343455922263178032723005773068198076546032660144203311111243401410918235235819993886557121682543178203704092079197379422911394593711900885670732037808059179811985960890069975061361910573648880202563894736614704578735190944594894832209344903222269624207891787078475951485072160140876010284709264231500908556650276271757423021344339052403319519708356038522123843200748514442937376809570596650412992556465751151511760491592643406515041513324658980461971543655890016920205070908367048065552583794421667629107306751968508962319848203878354283394725454438585253563686279250691661124798893102162725887414223932247075784041341179843577133023500745697808577978219614606194476801874276807103438882548317281625704574956266886446970544699426513995818992456106746725247587491183778432614722037552189431637474609477052392000565693767860127388536573983399590976712073563649512629427005247955980223033599591936538709374554230152766999105575747015282392273283093161604091949824129206900134679741899886981446735663180440539775789266848878954155634322388668545218133349204027950204864605907134259473010786873798285755943783174253715093376581190268963024260269711380756609600079448448022611341605388070658899896504916475357069359452484919346536078560570762459083089137601591087895201453695138257543555957026363116392485153054587109334063108224983025721186600614203038936353111293284275419399596449243225089062654027407982552981899686550445594494538238717414608852263442710466715224033580177695735592302376472192805072084381758405171975427449508776577021501513391850730378046221967986976789119106679036382074554066852848882093247667180487429983116039482163176564565796114227633276503119930175802996766606664796841076358748232321608010460222837163333830362329494599133996134592347323477305812289586659038276387937208852064221442738467233050244900909346925569001433063926389581780478353667726265104248740773298315770174543556540065688739533215038892910767895028307101656802138005783099627294650081691831605658301649626400464497905267929899145237090344137403416017810112258500542572807566211652526326114774855661319726345990557911135657194686880326568029196188829453295705641969096756459842896573582100144336292656460732322276433326054716453166590581440165819217327234948646109645208022171155238235260955994978914810754123313235211734670066317949580724927493144905303894154607822846029230143608414578418514826737520010630854535885454560890999253339822370796780905022233508436123291166114308850034616588517755112650917649270234131204815811273825729947612013734258492671100187106813628980457405591294810119122506717983317751605643704793774384209854111794869241104494051246642876418408839345758829054946009627399256913707264546287382443652866505936877852919712559252933621696159910358145)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [18662085013552287127045514213728320,18662085013551253730998051965771841,11419027014041464830125708208871153788551209026,10142403245062212829655950536351814,165507466064124594363943468190943682633,10348792708290509262703721594113902437301919819,430395450176852902573908046,2292269639852828987608914107501561836249168,275659882268902551153189028,49017397738574481209791742496342607249233917529900457477447849,93547167004268651739895692852985053797522456486360,2466208699613469635259201757657,93544669299027679888409646164401465973714239398399]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 17229139813409636482767769466483159830450114271697068096292108337933777037645566900488392221956097220514286179028856112274389066895982205846365682351829259752198623966009220980490700353451999262267879587082497022622973171957488691356306738874180569821105252755325288162795363863889704828347963458386772009771605758533408689528680338119213609495284678115049165217832221770578224942921314711547269398291388679759163648618419956474472113484413081513787017153227144679574748581552311330255168431914829657410308677384413090273541158734044641941638230781456404795050012851272896374378400768179314267232642730125548678916216919698371122178209406814653443665277691066497922502065659164025595286618760626068909394162501963947389116150928113163398053772776522468338071297124707790284047982171996903806445599177281236594087438888570219446604125386883001163735817060277568731349192787634004642117603825904333454791635313868101667102996614596477664543073413051500997472742836137536764918885111897877748300306292321288810495896473781825651985272445492263667553992591474766633650340836968723018592571222230717750252483972732431146170547742056231751538760545796521198136095964014541882248995105867197117762764717734607440856301461130905085509827888934616645089563821270848170713866551381572263264151352582197723108395583214910357985054331508356204932884727812835436550674761546723107042335891968038936829543076260205594016966447758541714116214794191247533206618545950353879098791901568068431228185623490850393908506350262010378855174125198369131548924624888486499374316360421941439659456285897428625926480380286451718660339493944925477738209714480538259497937367918228200867578325395012640576117811722205070263175554492619967626903947976364987025442725885363566910068742184945030809553169266582727003164272647685036920628687227785721141984937716671199283775274411734641915481087851479309184891864710877778072345747622850850116772696703477254440188107112243548666242877344942241674757259292352688370863510560719867664515367535720142126460231097745074813990196124398998954198082880081498927757575242139342985788698984950823937213159677194519977504509294405473447241016047600956497900904962698791854777258422903557727243024983905751835952025075192279080762934929894172686656956510471094190803114475020473411481277532404436549486882850641527550938298691413417162431829704634039460933099372637572353075060574583827847019348516998229737996162391326536800799127415154183336388131167602872770636656961569138079218503178915053953771884138791399231005482049762932696839676066935011932933029029704863799979525399652711478729644047044562074915950138815754624908301952889204066483896112251092583726511983019183050700234247658849946816606195263812485115983052683443163227416957976475387962714445635943688407082431791537914047394650031407288)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93544669299027679888389800437408802473628117803523,31436620939409270350349,11419027014041464830125708060198281107280437774,93544669299027679888558198971773141673407904260625,421298585266929197924987057068902013944529951638036136236422570514,3451284598551764623757417874713863319471189795132817621895694339318291,33798380764743577281044,31436639010990706172438,272038565460624654140482071,18580588900150483408262311039738392,251479742346921315980714522,132938378350962147772216498933049860635,1045432511915256424927356452833285079081500,33832327020622881808973414771335709,28885518618802798897955009057825310,83086567591551385888401228096664117793,628634167622506078871802309801978792696475356216124183557004632613,6277769288691841335473718653472567364481531602740190683686,6277772283674071635826523782373710808324509632659954377255,2270491568369928554535624974045293495231019,259946060457370807347814956,766317930897634753645689264996338167726281867960558125,766317930897634753645689264996342743023252689590198830,766317930897634753645689264996343038243215462980952623,766317930897634753645689245155447615886715482150838832,628634167622506078871802309802643568983341906124772844341812306489,28272141500726619175541253687571696050044677532057456881462408941228565050,626988663065184872829647340619421442181520186099257052013545169469,628634167622506078871802309802643568983356411758868693995144651326,421294166138267627663225431254479461835382705618549664813933699648,130089346144045516719658412369343649590618891493954,411423348677529032302524612483601332451608364500449780156870959689,284125314881619706343039562,1246940824760369556393043239429479640080971,2268138293475382792267421983308,5783329847841609833292479376442771590275153630137235590716075807646308,42297352802280612806780010737227906518617820413205434700479354043465245365,766317930897634753645689264996338167672249667548390115,1393924195968814243651219421443136458892005,1246936172300125031148315605062698527007464,2085377960683808421011162302776104528421614,18662085013551253731009049497969391,5983548104508639535768548356623111882229418132915501835004,11419027014041464830125708061081028416761013196,6277676489913423901865486296551150048416366389432432239586,766317930897634753647149895627269442042902167204176894,25318198064951033094534882180054220582611301965945823020463516892327590541032136975359]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 127700821665095205175494411873192827785096261353100540590185561437921328976464620902070366256169567866594162233775797998260048284535547690992827428529012039890811407348066553917347326454857988833178199468899753604294484142602292389685047918009379597559660190604006724373505761087745647844902919961040691857232292395861583621124628405386225051371327746373961581638681944943506680606482407525476043611983990636316274070336453152304489811461906160011058093163841917595033633503063131590951073844597393320815548592057502677317287110628417591412678844091045796098878585267531012492277020215902955385855838619004712478488370158245697628187137120463836082033098560286637670099962740294165490534727891426115809513421753462186772176194018401687530882354513885535457932440104042673841390826569422305756909536875080566243541064889740134405492064089211176049246266516422603517076816793981736184948915141460196198714426477928013851145541284297262016100374943483129152870769955872663567950641338531622333099914931026071467854843344317851825930178330352979842893293255912969479204571590803495128104339405032065323428656983373508528762350393399785153138942065038707746747794439523342914996700257249546647152382426022219973636472725732010848017619113353685689240879542683809095963727207085731051682990694942060523414353214493341406649242290890693054424751814101822747402310695229230228836452193940115762973726659294418687146853868764573938430288503059668159644724233044729268183102810099394270372878677927034413451964271414295603734574267941313753235975265783969837152218310889877922376379776977000466952842285473858224420207901187493210856524663096698624680919528496308397173825181853702253936103622398717507254984618782394052108546104236658241012543504005899907262050659849453138228488892182652504791591824372404105399956031703661562404666295097038599370313335304731404301970404424800065662053524059614389976776747020015686338903103621810081979139440730128160704744732056033918903521020981848867882760379855426222652291228470842822590632776662878743223194935638699330752327368464273792728496300975700112712103194588742807591110619405383198150564370780314196042937972668318860126041417528606811423414291877868501711244173831387132677591855608260127931363866445842595180946798216502942725800664002288531195643340837729977444504532023636976780868532450647767960865279071706141492487558752805040747965129680651797332450138256204047049827850104432109687701067000924822672876955412906392081678878650668120402506299112220504286701737883725551670081581593715564536976996149811360125880570361080027460404492055694284511991730402534428056061461488051780269407626996027940724280605401183694122849636158417626765762964761621346377278718088673328602154480005903760015064509672274438901163210406115509591217864052739446409990729874179723490978699286398580735891216552491765134927099791514364377994515874190023805395602588042116789018309923150905509801163359275083838923077841844210484306451089895208992144979374862534415985368669731607372915878342492451734828697150965615111973118134360115045)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [11419027014041464830125712193367873709814359271,11419027014041464830125708060774783642099819925,11419027014041464830125708060198296501517329851,38873709175007099552553966840744092367023685012528112767006377802650658245,51427633054703948177257841637488595096510773219876148876715519]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 24102885601247684988497256522947469740837782897946031979029351835897393810487044939071934886852072455271470747764460026481397374267670678658976959621736896750453049966210882858402950505115728820701809312536612353526308276874729628388526513453443437551577245647603266861811286656437914252853120436605447203285719810173216830092001791234150105938313749289301698179874972637867199225348905069570113390518979911403310316633256545087884813639426387358434255434653851768086152825721873235713410204911806117611894516115937951836964008228943663054184980503209653434210851520811361432025096874018636715600999877512863485180211531710849379650887401614509972988638124020667690450754435007237328375591203679889381403834291222394947941044772015606877248021590311705910128049478931485646970135712450789483786247863774811500688784760496960009608788061599771568956294190321392835833892795828926064610195958272759290364984407345127491365598133540258500927760231880546269929903304424421106811664845074639067942942031580719887836590124194768065716036824618984910909775651829386972739475345277589041895121636978617482700513323058242948400841372293813971705845959216634133305147187843954708836092347738569893740751285875077652370926534064851303275968314910756294732770724175210156309302749369990921867603206213020335501178299142605377200232572104089006040402000275574709138427519867011177641560335117169404338613701842081826018770435237392908001047529972227687181451059866322665066591571888099384827007863032686752543164758422412792470207563068513671692047998750842592529874406456791373900913831691837949613157722084124083637879646502566599196358488215213145237206645869459805292269204951958208321918630648171872357766982145513725366894706512991078395658412857081765863060135238986009558078047433631355048759417567590829565232743606556051354625776304138492439657635931623652014511688158044636424222696558010272746572802668316236873047952124458522765693968759930575686853337513562924691403074742200946171383977138791856966104956517168052594127572207983214873023892076342662125597088188167368162591885537646633035130149130279099457128341962091259260654157634695706003828196474959144148635277109386538805227363442402890160031720782444569056656533283136772764726428123095426937165870314020742207146014057291921812936107068364509326094636912187240613514086928319736024249868721433501047823101005801145770471315657035576903484619547854560673112647636251536907181577297980479465257093488716892773357194407636001015853977021921735182551833078782123136627232339733843954631476066978053058562411104983140692757236737095212568336755652413824021046260773661274684685833641622588376310648166421515616270649540631113054713580971545026454880482134200)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1393924196049983499771204597192172986738195]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 20 s11 9728 (Replay.Compact.unpack 20 9728 564469404497028506895925798224414559003279952032160090535041666616657229152946626973944102787230600556)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996276704754291144284131729567579389173116203696128 := by
  have h := step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))) 9747
  rw [show get s12 9747 = 115792089237316195430448824996276704754291144284131729567579389173116203696128 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have bit9 : assign z 62 = true := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195430448824996276704754291144284131729567579389173116203696128 : Nat).testBit i → i=41 ∨ i=45 ∨ i=64 ∨ i=125 ∨ i=157 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996276704754291144284131729567579389173116203696128 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996276704754291144284131729567579389173116203696128 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996276704754291144284131729567579389173116203696128 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=64 ∨ i.val=125 ∨ i.val=157 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
