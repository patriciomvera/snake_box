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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 2348851203))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))))) (.fork (.fork (.fork (leaf 9866092675) (leaf 10939834499)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 10939949187) (.fork (leaf 58638879653990817760051331) (leaf 7147429601283)))))) (.fork (.fork (.fork (.fork (leaf 11545476112387) (leaf 11545744547843)) (.fork (leaf 37934023614467) (leaf 20342374440963))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))) (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (leaf 7231862348606289805445))) (.fork (.fork (leaf 1105927) (leaf 39033266823171)) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 109411004637315)) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (.fork (leaf 1122313) (leaf 22541129293829)) (.fork (leaf 22541666164741) (.fork (leaf 22541666230281) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79791760533807327459983364) (leaf 84122371432581)) (.fork (leaf 110511187370117) (leaf 110511187435657))) (.fork (.fork (leaf 7379382255801213173892) (leaf 7379454313395251101828)) (.fork (leaf 1138699) (.fork (leaf 41232558546947) (leaf 41232692764675)))))) (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 41234571812867)) (.fork (leaf 111609893707907) (leaf 111610027925635))) (.fork (.fork (leaf 111610833232003) (leaf 111611906973827)) (.fork (leaf 1155085) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 7527046280383705464964)))) (.fork (.fork (leaf 1171471) (leaf 25840603766799)) (.fork (leaf 96217938927759) (.fork (leaf 7600842271574514024582) (leaf 1187857)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 18143082815497) (leaf 44532435656713)) (.fork (leaf 82209907429036952849072140) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674566190327676371080) (leaf 7674638247921714299016)) (.fork (leaf 7674638256168252850316) (.fork (leaf 7674638256168252850312) (leaf 12645793161219))))) (.fork (.fork (.fork (leaf 14844816416771) (leaf 28038955950083)) (.fork (leaf 82814444134824463330082835) (leaf 83023128322179))) (.fork (.fork (leaf 85222151577731) (leaf 116008477155459)) (.fork (leaf 85222285795459) (.fork (leaf 116008611373187) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 7748434236364146507923) (leaf 1220629)) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (.fork (leaf 46732801122323) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 46732801155093) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801122309) (leaf 83418980732527781374738436)) (.fork (leaf 86321931657363) (.fork (leaf 99516071190675) (leaf 117108257235091)))) (.fork (.fork (leaf 99516339626131) (leaf 117108525670547)) (.fork (leaf 117110136283283) (.fork (leaf 86321931657349) (leaf 99516339658901)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (leaf 117110136316053))) (.fork (.fork (leaf 99516339626117) (leaf 117108525670533)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 7822230218758660702340))))) (.fork (.fork (.fork (leaf 1237015) (leaf 84023517546404981246148614)) (.fork (leaf 87421443301523) (leaf 100615582834835))) (.fork (.fork (leaf 100615985504407) (leaf 118209782161559)) (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 7895918115861830975622)))))) (.fork (.fork (.fork (.fork (leaf 1253401) (leaf 31338296188951)) (.fork (leaf 48932092846103) (leaf 18143619751945))) (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 119307280507029)) (.fork (leaf 101715631349911) (.fork (leaf 101715094462601) (leaf 119307280507017)))) (.fork (.fork (leaf 119309428007063) (leaf 101715631349909)) (.fork (leaf 101715094446217) (.fork (leaf 119309428007061) (leaf 119309428007049)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488)) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161576584))) (.fork (.fork (leaf 7969822190145161560200) (leaf 1269787)) (.fork (leaf 85232590957988797898440714) (.fork (leaf 87421711769747) (leaf 102815008792731))))) (.fork (.fork (.fork (leaf 120407194837147) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 120407194820755))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 18143888236557) (.fork (leaf 18143888187405) (leaf 85837127663780156267462668)))))) (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 121506572230797)) (.fork (leaf 88521223348365) (leaf 121506572181645))) (.fork (.fork (leaf 6936696433977169445004) (leaf 8117414157133615939732)) (.fork (leaf 8117414157133615939724) (.fork (leaf 8117414155484147122316) (leaf 8117414157133615890572))))) (.fork (.fork (.fork (leaf 1302559) (leaf 52229017165851)) (.fork (leaf 86440483642843358226989070) (leaf 86441664369572614550798358))) (.fork (.fork (leaf 86441664369572614550798350) (leaf 86441664369572614550765582)) (.fork (leaf 122606218076311) (.fork (leaf 122606218043535) (leaf 7010483411371519295630)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142)) (.fork (leaf 1318945) (leaf 18144022437905))) (.fork (.fork (leaf 35736342749209) (leaf 53328528793625)) (.fork (leaf 35736342749201) (.fork (leaf 53328528793617) (leaf 53330676293663))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 53330676293661) (leaf 35736342700049))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 87046200935750735069642768) (.fork (leaf 88521357631641) (leaf 88521357631633)))))) (.fork (.fork (.fork (.fork (leaf 123705863954589) (leaf 123705863954577)) (.fork (leaf 88521223381137) (leaf 123705863938201))) (.fork (.fork (leaf 123705863938193) (leaf 123705863905425)) (.fork (leaf 1335331) (.fork (leaf 23642117529603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 124805644050563) (.fork (leaf 94019452690563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (.fork (leaf 29139809902627) (leaf 55528088969251)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 29140078338083) (leaf 55528894275619)) (.fork (leaf 29140078370853) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528894275589))))) (.fork (.fork (.fork (leaf 99517145063587) (leaf 125905424130211)) (.fork (leaf 99517413499043) (leaf 125906229436579))) (.fork (.fork (leaf 99517413531813) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125906229436549) (leaf 6641602578041397330052))) (.fork (.fork (leaf 8412490009117514285188) (leaf 8412526037914533249156)) (.fork (leaf 8412526040113556504708) (.fork (leaf 1368103) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005875314855)) (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007)))) (.fork (.fork (leaf 8486285992611741450374) (leaf 1384489)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (.fork (leaf 101716705222823) (leaf 101716168335497)) (.fork (leaf 128105521160359) (.fork (leaf 8560118009301034123428) (leaf 8560118005452542083208))))) (.fork (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58826892337187) (leaf 90068884532267569981440010))) (.fork (.fork (leaf 102816082665643) (leaf 102815948431523)) (.fork (leaf 129205167038635) (.fork (leaf 102816082649251) (leaf 129205167055019)))))) (.fork (.fork (.fork (.fork (leaf 129205167022243) (leaf 8633859947400709554314)) (.fork (leaf 1417261) (leaf 59926403964941))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292645)) (.fork (leaf 130303739125925) (.fork (leaf 97318390243469) (leaf 130304007577765)))) (.fork (.fork (leaf 130304007577741) (leaf 6936768500368374268044)) (.fork (leaf 8707709976289488486564) (.fork (leaf 8707709976289488486540) (leaf 8707709974640019669132)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8707709976289488437388) (leaf 1433647)) (.fork (leaf 61026184060971) (leaf 34637770743847))) (.fork (.fork (leaf 25841409253391) (leaf 61026049810471)) (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 91277957943850287122169870))))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 97318524510375)) (.fork (leaf 131403384971431) (leaf 8781505959233624260750))) (.fork (.fork (leaf 1450033) (leaf 35737416622125)) (.fork (leaf 62125695688749) (.fork (leaf 35737416622121) (leaf 26941189333009)))))) (.fork (.fork (.fork (.fork (leaf 62125695688745) (leaf 62126769446959)) (.fork (leaf 62125695688721) (leaf 35737416605737))) (.fork (.fork (leaf 26941055115281) (leaf 62125695672361)) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 35737416572945))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62125695639569)) (.fork (leaf 62126769446929) (leaf 132503030849681))) (.fork (.fork (leaf 97318390276241) (leaf 132503030833321)) (.fork (leaf 132503030833297) (.fork (leaf 132503030800529) (leaf 7084346957107568115856)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8855301943827497320616) (leaf 8855301943827497287824)) (.fork (leaf 1466419) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (.fork (leaf 133603213615283) (leaf 133602810945699))))) (.fork (.fork (.fork (leaf 133602810945683) (leaf 133603213631667)) (.fork (leaf 133602945163427) (leaf 133603213598883))) (.fork (.fork (leaf 133603213598867) (leaf 1482805)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))) (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 101716973625493) (leaf 6936804533563976614036))) (.fork (.fork (leaf 9002857885867424759972) (leaf 9002857885867424759956)) (.fork (leaf 9002839869819446395028) (.fork (leaf 9002857884217955877012) (leaf 9002857885867424645268))))) (.fork (.fork (.fork (leaf 1499191) (leaf 135802505339063)) (.fork (leaf 101717107859607) (.fork (leaf 7010591510958326464662) (leaf 9076653869361651925158)))) (.fork (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654)) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (leaf 31339638497305))) (.fork (.fork (leaf 66524279119913) (leaf 66524279119897)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 66524279021593) (leaf 101717107974313)) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 101717107875993) (leaf 136901614297257)) (.fork (leaf 136901614297241) (.fork (leaf 101716973658265) (leaf 136901614280873)))))) (.fork (.fork (.fork (.fork (leaf 136901614280857) (leaf 136901614182553)) (.fork (leaf 9150449853405299277976) (leaf 94905178124558541550665770))) (.fork (.fork (leaf 94905178124558541550665754) (leaf 105015911211163)) (.fork (leaf 102816351084699) (.fork (leaf 7010609527555859234970) (leaf 9224227824150620029098))))) (.fork (.fork (.fork (leaf 9224227824150620029082) (leaf 9224227824150619963546)) (.fork (leaf 9224218816401005428890) (.fork (leaf 9224227823600260169882) (leaf 35738222026805)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 35738221912093) (.fork (leaf 33538661785629) (leaf 1564735)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 69823350956091) (leaf 35738356146207)) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (.fork (leaf 69823216607263) (leaf 105015911309487)) (.fork (leaf 105015911309471) (.fork (leaf 140200551866551) (leaf 105015911243935))))) (.fork (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833775))) (.fork (.fork (leaf 140200551833759) (leaf 140200551768223)) (.fork (leaf 35738222010417) (.fork (leaf 35738222010401) (leaf 70922862567481)))))) (.fork (.fork (.fork (.fork (leaf 35738221944865) (leaf 70922862567473)) (.fork (leaf 96716463925156082222497824) (leaf 96718788228421268288241712))) (.fork (.fork (leaf 96718788228421268288241696) (leaf 96718788228421268288176160)) (.fork (leaf 96718788228421268019740704) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 6912811079)) (.fork (leaf 4899528711) (.fork (leaf 6912925767) (leaf 5839052807))))) (.fork (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 13893181639) (leaf 14430052551))) (.fork (.fork (leaf 15503794375) (leaf 13490512007)) (.fork (leaf 14430101703) (.fork (leaf 15503843527) (leaf 15503909063)))))) (.fork (.fork (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 57729259987013))) (.fork (.fork (leaf 48933703852103) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 119310502125765) (leaf 128106595147973)) (.fork (leaf 110514274869385) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 8560262142083443753096)) (.fork (leaf 74) (.fork (leaf 202) (leaf 817072465783336024931681452042)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (.fork (leaf 14698537163) (leaf 15772278987)) (.fork (leaf 15772377291) (.fork (leaf 14698504331) (leaf 15772246155))))) (.fork (.fork (.fork (leaf 70730204155725631133859978) (leaf 44535388921925)) (.fork (leaf 44535388921869) (leaf 42336231399437))) (.fork (.fork (leaf 59929625469003) (leaf 51132458688525)) (.fork (leaf 59928551710733) (.fork (leaf 114912724082885) (leaf 121510062301387)))))) (.fork (.fork (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (leaf 130305886871749))) (.fork (.fork (leaf 112713566560397) (leaf 130306960629963)) (.fork (leaf 121509793849485) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599)))) (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 113813078204559) (leaf 1712209)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 8855446076609906966728)) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 102762974726248130400632852))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 121510599237843)) (.fork (leaf 121510330785989) (.fork (leaf 121510599237829) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 9003002018649834406084) (leaf 8117540287063797563540)) (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)))) (.fork (.fork (leaf 9003002018649834291348) (leaf 48934106587207)) (.fork (leaf 52232775721031) (.fork (leaf 48934106488855) (leaf 119311441748167)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 122610110881991) (leaf 135804250415303)) (.fork (leaf 119311441649815) (leaf 122609976631495))) (.fork (.fork (leaf 118211661586583) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 1777753) (leaf 66526426882133)) (.fork (leaf 66526963769431) (leaf 66526426882073))) (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526963769417)))))) (.fork (.fork (.fork (.fork (leaf 66526963769369) (leaf 66526426767385)) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344))) (.fork (.fork (leaf 123709622509781) (leaf 136903762043093)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (leaf 136904298930389)) (.fork (leaf 123709622493337) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 8265118743802991411352) (leaf 9150593986187843141784)) (.fork (leaf 52232909840411) (leaf 122610379350219))) (.fork (.fork (leaf 121510733439179) (leaf 138003542139083)) (.fork (leaf 121510733373595) (.fork (leaf 122610245066955) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 9224371956933029675162) (leaf 1810525)) (.fork (leaf 123709890978005) (leaf 139103322218715))) (.fork (.fork (leaf 123709890977949) (leaf 139103053766869)) (.fork (leaf 121510733455517) (.fork (leaf 139103053766813) (leaf 123709890928845)))))) (.fork (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (.fork (leaf 139103322218653) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 139103053652125))))) (.fork (.fork (.fork (leaf 9298167940976811344076) (leaf 1826911)) (.fork (leaf 69825498701915) (leaf 69825498701911))) (.fork (.fork (leaf 69825498701855) (leaf 69825364451359)) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140202833862875) (leaf 123710025195679)) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (.fork (leaf 140202833862815) (leaf 140202699612375)) (.fork (leaf 140202699612319) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))))) (.fork (.fork (.fork (leaf 9371950412022486253726) (leaf 1843297)) (.fork (leaf 53332690018385) (leaf 53332690018337))) (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 123709890961617) (leaf 9445746397716005191888)))))) (.fork (.fork (.fork (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840)) (.fork (leaf 9445746397716005126304) (leaf 9445746397715736690848))) (.fork (.fork (leaf 9445746396616225063072) (leaf 1859683)) (.fork (leaf 63229100073059) (.fork (leaf 63228697403427) (leaf 133606166798563))))) (.fork (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (.fork (leaf 8634112179769926238370) (leaf 1876069)))) (.fork (.fork (leaf 57731139264581) (leaf 107598678076773038304280644)) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678058756990325784612)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852)) (.fork (leaf 130307497681093) (leaf 130307497681061))) (.fork (.fork (leaf 125909316706469) (leaf 134706081112293)) (.fork (leaf 134705812644037) (.fork (leaf 134705812644005) (leaf 134706081079493))))) (.fork (.fork (.fork (leaf 134706081079461) (leaf 9003074085041039229124)) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236))) (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (.fork (leaf 1892455) (leaf 61029942616135)))))) (.fork (.fork (.fork (.fork (leaf 57731273252903) (leaf 61029808136231)) (.fork (leaf 128108608643271) (leaf 131407277777095))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (.fork (leaf 131407143297191) (leaf 135805189808295))))) (.fork (.fork (.fork (leaf 9076870068535266394278) (leaf 1908841)) (.fork (leaf 66527500755045) (.fork (leaf 57731273498665) (leaf 66528037642343)))) (.fork (.fork (leaf 66527500754985) (leaf 66528037642341)) (.fork (leaf 62129454227497) (.fork (leaf 66527500738633) (leaf 66527500738601)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66528037642313)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (.fork (leaf 128108608659625) (leaf 136905372803303))))) (.fork (.fork (.fork (leaf 136904835915945) (leaf 136905372803301)) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 136905372803273) (.fork (leaf 136905372803241) (leaf 9150666052579048063144)))))) (.fork (.fork (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052578913616040) (leaf 1925227))) (.fork (.fork (leaf 61030211084363) (leaf 59930564976683)) (.fork (leaf 61030076604459) (.fork (leaf 131407546245323) (leaf 130307900334283))))) (.fork (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712109) (.fork (leaf 59930565189677) (leaf 62129722662957)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 59930162339885)) (.fork (leaf 110016824881924623630630988) (leaf 132507057873125))) (.fork (.fork (leaf 139104396091627) (leaf 132507057873069)) (.fork (leaf 139104127639781) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (leaf 132507057627309))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 8855504637150434525356) (.fork (leaf 9298240007368015970476) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574827) (leaf 69826572574823)) (.fork (leaf 69826572574767) (leaf 69826438291503))) (.fork (.fork (leaf 110620845065368920025317422) (leaf 110621361574202983892762670)) (.fork (leaf 132507192090855) (.fork (leaf 140203907735787) (leaf 132507192090799))))) (.fork (.fork (.fork (leaf 140203907735783) (leaf 132507192058031)) (.fork (leaf 140203907735727) (leaf 140203773485287))) (.fork (.fork (leaf 140203773485231) (leaf 140203773452463)) (.fork (leaf 8855513644349823500462) (.fork (leaf 9372026984762365821102) (leaf 9372022478413690945710)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1974385) (leaf 62129856913457)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 132507057856689) (.fork (leaf 9445818464107210014928) (leaf 9445818464107210014896))))) (.fork (.fork (.fork (leaf 8892402629997261095088) (leaf 9445818464107209818288)) (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056))) (.fork (.fork (leaf 114) (leaf 242)) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267)))))) (.fork (.fork (.fork (.fork (leaf 7852679219) (leaf 8255365235)) (.fork (leaf 7986896995) (leaf 7986896979))) (.fork (.fork (leaf 7986896947) (leaf 8255332451)) (.fork (leaf 8255332403) (.fork (leaf 7718330451) (leaf 7718330419))))) (.fork (.fork (.fork (leaf 7718199347) (leaf 916112505662633731795905560626)) (.fork (leaf 16577896691) (.fork (leaf 16846332147) (leaf 16443662563)))) (.fork (.fork (leaf 16443662547) (leaf 16443662515)) (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16577880243) (leaf 16846315747)) (.fork (leaf 16846315731) (leaf 16846315699))) (.fork (.fork (leaf 16309313747) (leaf 16309313715)) (.fork (leaf 16309182643) (.fork (leaf 75566940623010503428030642) (leaf 2007157))))) (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 64329148571733))) (.fork (.fork (leaf 64329148571701) (leaf 64329148440629)) (.fork (leaf 139104933028083) (.fork (leaf 136905641320677) (leaf 136905641320661)))))) (.fork (.fork (.fork (.fork (leaf 136905641320629) (leaf 139104664576229)) (.fork (leaf 139104664576213) (leaf 139104664576181))) (.fork (.fork (leaf 134706483732693) (leaf 134706483732661)) (.fork (leaf 134706483601589) (.fork (leaf 9298276040562678857908) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69827109511283) (leaf 66528440377447)) (.fork (leaf 66528440377431) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (.fork (leaf 140204310421735) (leaf 140204310421719)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140204310421687) (leaf 135805995376823)) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))) (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905641238745)) (.fork (leaf 136905641238713) (leaf 9445854497302812360920))) (.fork (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)) (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)))))) (.fork (.fork (.fork (.fork (leaf 2056315) (leaf 69827243696235)) (.fork (leaf 69827243696219) (leaf 69827243696187))) (.fork (.fork (leaf 140204713140467) (leaf 139105067229419)) (.fork (leaf 139105067229403) (.fork (leaf 139105067229371) (leaf 140204578857195))))) (.fork (.fork (.fork (leaf 140204578857179) (leaf 140204578857147)) (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 9445872513900345131228)))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (.fork (leaf 9335178535360133824700) (leaf 9445872510601273245884)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825007)) (.fork (leaf 70927023792239) (leaf 115457138711704186634747998))) (.fork (.fork (leaf 115457138711704186634747966) (leaf 115457138711704186634616894)) (.fork (leaf 115457138711704186097745982) (.fork (leaf 115457138711701987074490430) (leaf 9445881521099734106334))))) (.fork (.fork (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)) (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766))) (.fork (.fork (leaf 9408965512754617893054) (leaf 70927023808625)) (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743073)))))) (.fork (.fork (.fork (.fork (leaf 70927023743041) (leaf 70927023611969)) (.fork (leaf 70926621089889) (leaf 70926621089857))) (.fork (.fork (leaf 70926620958785) (leaf 70926084087873)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139))))) (.fork (.fork (.fork (leaf 3227907) (leaf 3252619)) (.fork (leaf 3260675) (leaf 3285391))) (.fork (.fork (leaf 3293443) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761))) (.fork (.fork (leaf 3211529) (leaf 3227913)) (.fork (leaf 3293449) (.fork (leaf 3244301) (leaf 3457297))))) (.fork (.fork (.fork (leaf 3490067) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3326231))) (.fork (.fork (leaf 3375385) (leaf 3424537)) (.fork (leaf 3473689) (.fork (leaf 3490073) (leaf 3522841)))))) (.fork (.fork (.fork (.fork (leaf 3195163) (leaf 3490077)) (.fork (leaf 3359007) (leaf 3440927))) (.fork (.fork (leaf 3522847) (leaf 3211553)) (.fork (leaf 3244321) (.fork (leaf 3293473) (leaf 3211559))))) (.fork (.fork (.fork (leaf 3227943) (leaf 3309863)) (.fork (leaf 3326247) (.fork (leaf 3375401) (leaf 3408169)))) (.fork (.fork (leaf 3424553) (leaf 3457321)) (.fork (leaf 3522857) (.fork (leaf 3195179) (leaf 3244331)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3309867) (leaf 3326251)) (.fork (leaf 3375405) (leaf 3391789))) (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3359023) (.fork (leaf 3457327) (leaf 3375413))))) (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3350935) (.fork (leaf 3375425) (leaf 3408193)))))) (.fork (.fork (.fork (.fork (leaf 3440961) (leaf 3473729)) (.fork (leaf 3506497) (leaf 3522881))) (.fork (.fork (leaf 3547567) (leaf 3342661)) (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))))) (.fork (.fork (.fork (leaf 3260743) (leaf 3293511)) (.fork (leaf 3342663) (.fork (leaf 3195211) (leaf 3244363)))) (.fork (.fork (leaf 3293515) (leaf 3391829)) (.fork (leaf 3490133) (.fork (leaf 3539285) (leaf 3178841)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3211609) (leaf 3227993)) (.fork (leaf 3277145) (leaf 3244383))) (.fork (.fork (leaf 3293535) (leaf 3318163)) (.fork (leaf 3342687) (.fork (leaf 3375457) (leaf 3440993))))) (.fork (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (leaf 3391845))) (.fork (.fork (leaf 3424613) (leaf 3457381)) (.fork (leaf 3539301) (.fork (leaf 3195245) (leaf 3309933)))))) (.fork (.fork (.fork (.fork (leaf 3211631) (leaf 3244399)) (.fork (leaf 3285391) (leaf 3309935))) (.fork (.fork (leaf 3342703) (leaf 3375473)) (.fork (leaf 3408241) (.fork (leaf 3441009) (leaf 3457393))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3506545)) (.fork (leaf 3539313) (.fork (leaf 3359091) (leaf 3539315)))) (.fork (.fork (leaf 3252619) (leaf 3375481)) (.fork (leaf 3408249) (.fork (leaf 3424633) (leaf 3449251)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3473785) (leaf 3506553)) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3416479)) (.fork (leaf 3359103) (.fork (leaf 3383707) (leaf 3473791))))) (.fork (.fork (.fork (leaf 3506559) (leaf 3539327)) (.fork (leaf 67) (leaf 195))) (.fork (.fork (leaf 1138695) (leaf 1105931)) (.fork (leaf 10200743943) (.fork (leaf 10201653272) (leaf 10603446279)))))) (.fork (.fork (.fork (.fork (leaf 10604306462) (leaf 11677319175)) (.fork (leaf 11678048302) (leaf 12080021511))) (.fork (.fork (leaf 12080701492) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303))))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (.fork (leaf 15301640199) (leaf 15301927012)))) (.fork (.fork (leaf 16107044871) (leaf 16107233392)) (.fork (leaf 16643981319) (.fork (leaf 16644104312) (leaf 16912449543)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912539772) (leaf 17046683655)) (.fork (leaf 17046757502) (leaf 9663807499))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 10603446283) (.fork (leaf 10604339230) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (leaf 1695755))) (.fork (.fork (leaf 1138767) (leaf 1695883)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 15033171979)))))) (.fork (.fork (.fork (.fork (leaf 15033524320) (leaf 15301640203)) (.fork (leaf 15301959780) (leaf 16107044875))) (.fork (.fork (leaf 16107266160) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 16912449547) (leaf 16912572540))))) (.fork (.fork (.fork (leaf 17046683659) (leaf 17046790270)) (.fork (leaf 86871082516496) (.fork (leaf 98965710602256) (leaf 9664323600)))) (.fork (.fork (leaf 13892714512) (leaf 136349106503696)) (.fork (leaf 138548129792016) (.fork (leaf 86871619387416) (leaf 95667712540696)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 10201194520)) (.fork (leaf 13892780056) (leaf 116558433779736))) (.fork (.fork (leaf 123155503644696) (leaf 125354526933016)) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 138548666662936))))) (.fork (.fork (.fork (leaf 139648178307096) (leaf 95668115193886)) (.fork (leaf 98966650126366) (leaf 10603847710))) (.fork (.fork (leaf 13892829214) (leaf 116558836432926)) (.fork (leaf 123155906297886) (.fork (leaf 125354929586206) (leaf 131951999451166)))))) (.fork (.fork (.fork (.fork (leaf 136350046027806) (leaf 138549069316126)) (.fork (leaf 139648580960286) (leaf 98967723868206))) (.fork (.fork (leaf 11677589550) (leaf 13892960302)) (.fork (leaf 116559910174766) (.fork (leaf 123156980039726) (leaf 131953073193006))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 138550143057966)) (.fork (leaf 139649654702126) (.fork (leaf 12080242740) (leaf 13893009460)))) (.fork (.fork (leaf 116560312827956) (leaf 123157382692916)) (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 14227767375) (leaf 14228774996))) (.fork (.fork (leaf 15033172047) (leaf 15034081376)) (.fork (leaf 15301640271) (.fork (leaf 15302516836) (leaf 16107044943))))) (.fork (.fork (.fork (leaf 16107823216) (leaf 16643981391)) (.fork (leaf 16644694136) (leaf 16912449615))) (.fork (.fork (leaf 16913129596) (leaf 17046683727)) (.fork (leaf 17047347326) (.fork (leaf 123159530176596) (leaf 125358553464916)))))) (.fork (.fork (.fork (.fork (leaf 131955623329876) (leaf 136353669906516)) (.fork (leaf 138552693194836) (leaf 139652204838996))) (.fork (.fork (leaf 125359358771296) (leaf 131956428636256)) (.fork (leaf 136354475212896) (.fork (leaf 138553498501216) (leaf 139653010145376))))) (.fork (.fork (.fork (leaf 131956697071716) (leaf 136354743648356)) (.fork (leaf 138553766936676) (.fork (leaf 139653278580836) (leaf 136355548954736)))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)),⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩,⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [4, 8] (by decide)),(m.upC 0 1 [4, 16] (by decide))⟩,⟨(m.upC 0 1 [8, 16] (by decide)),⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.upC 1 0 [0, 3, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 9] (by decide)),⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 17, 33] (by decide)),(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩⟩,⟨⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 6, 34] (by decide)),⟨(m.upC 2 0 [0, 10, 34] (by decide)),(m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨⟨(m.sepC 3 (by decide)),(m.upC 3 0 [1, 7, 19] (by decide))⟩,⟨(m.upC 3 0 [1, 11, 19] (by decide)),⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [11, 19, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩,⟨⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)),(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩,⟨(m.sepC 4 (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩,⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),(m.upC 4 1 [0, 20, 36] (by decide))⟩,⟨(m.sepC 5 (by decide)),⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),⟨(m.upC 5 1 [13, 21, 37] (by decide)),(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩,⟨⟨(m.sepC 6 (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩,⟨(m.upC 6 1 [7, 14, 22] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.sepC 7 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 7 0 [5, 3, 15] (by decide)),(m.upC 7 0 [3, 15, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 10, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)),(m.upC 8 0 [9, 0, 24] (by decide))⟩,⟨(m.lowC 8 0 [9, 10, 12, 24, 40] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [9, 0, 40] (by decide))⟩,⟨(m.upC 8 1 [10, 12, 0] (by decide)),⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩,⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [11, 1, 25] (by decide)),⟨(m.upC 9 0 [11, 25, 41] (by decide)),(m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)),(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 11, 13] (by decide)),⟨(m.upC 9 1 [8, 11, 25] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 25, 41] (by decide)),⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [11, 1, 25] (by decide))⟩,⟨(m.upC 9 1 [11, 1, 41] (by decide)),(m.upC 9 1 [11, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 25, 41] (by decide)),⟨(m.upC 9 1 [1, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 10 (by decide)),(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [11, 8, 14] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩⟩,⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 11 (by decide)),(m.upC 11 0 [10, 15, 27] (by decide))⟩,⟨(m.upC 11 0 [10, 27, 43] (by decide)),(m.upC 11 0 [9, 15, 3] (by decide))⟩⟩,⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 11 1 [10, 9, 27] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),⟨(m.upC 11 1 [10, 3, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩,⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.upC 11 1 [9, 27, 43] (by decide)),(m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),(m.sepC 12 (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [13, 14, 44] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.upC 13 0 [12, 15, 5] (by decide)),⟨(m.upC 13 0 [15, 9, 5] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 13 1 [12, 9, 45] (by decide)),(m.upC 13 1 [12, 5, 45] (by decide))⟩,⟨(m.upC 13 1 [15, 9, 5] (by decide)),(m.upC 13 1 [9, 5, 45] (by decide))⟩⟩,⟨⟨(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide)),(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide)),(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.upC 14 1 [12, 10, 46] (by decide)),⟨(m.upC 14 1 [10, 6, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩,⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 11, 47] (by decide))⟩,⟨(m.upC 15 0 [14, 7, 31] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [14, 31, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [13, 7, 31] (by decide))⟩,⟨(m.upC 15 0 [13, 31, 47] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),(m.upC 15 0 [7, 31, 47] (by decide))⟩,⟨(m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 7] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [17, 0, 48] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 19, 49] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)),(m.upC 17 0 [19, 25, 49] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 1] (by decide)),⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 1 [16, 19, 25] (by decide)),(m.upC 17 1 [16, 19, 49] (by decide))⟩,⟨(m.upC 17 1 [16, 21, 25] (by decide)),(m.upC 17 1 [16, 25, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)),(m.upC 17 1 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 1 [19, 25, 1] (by decide)),⟨(m.upC 17 1 [19, 25, 49] (by decide)),(m.upC 17 1 [19, 1, 49] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 17 1 [21, 25, 1] (by decide)),(m.upC 17 1 [21, 25, 49] (by decide))⟩,⟨(m.upC 17 1 [25, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩⟩,⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)),(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩,⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)),(m.upC 18 1 [19, 26, 50] (by decide))⟩,⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩⟩,⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),(m.sepC 19 (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)),(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩,⟨(m.upC 19 1 [18, 17, 27] (by decide)),(m.upC 19 1 [18, 17, 51] (by decide))⟩⟩,⟨⟨(m.upC 19 1 [18, 23, 27] (by decide)),(m.upC 19 1 [18, 27, 3] (by decide))⟩,⟨(m.upC 19 1 [18, 27, 51] (by decide)),⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)),(m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 16, 52] (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),(m.upC 20 1 [21, 16, 28] (by decide))⟩,⟨(m.upC 20 1 [21, 28, 52] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 20 1 [16, 28, 52] (by decide)),(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))⟩,⟨(m.sepC 21 (by decide)),(m.upC 21 0 [20, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 17] (by decide))⟩,⟨(m.upC 21 1 [20, 17, 53] (by decide)),⟨(m.upC 21 1 [23, 17, 5] (by decide)),(m.upC 21 1 [23, 17, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 21 1 [23, 5, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩,⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [23, 20, 54] (by decide)),(m.upC 22 0 [20, 18, 30] (by decide))⟩⟩,⟨⟨(m.upC 22 0 [20, 18, 6] (by decide)),(m.upC 22 0 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 0 [20, 6, 54] (by decide)),⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.upC 22 1 [23, 20, 18] (by decide))⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩,⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 19, 31] (by decide)),(m.upC 23 0 [22, 19, 7] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 19, 55] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 31] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [21, 19, 7] (by decide)),(m.upC 23 0 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 0 [19, 31, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [19, 31, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩,⟨(m.upC 23 0 [31, 7, 55] (by decide)),(m.upC 23 1 [22, 7, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 19, 7] (by decide)),(m.upC 23 1 [21, 19, 55] (by decide))⟩,⟨(m.upC 23 1 [21, 7, 55] (by decide)),⟨(m.upC 23 1 [19, 7, 55] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide)),(m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))⟩,⟨(m.sepC 24 (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),⟨(m.upC 24 1 [25, 28, 56] (by decide)),(m.upC 24 1 [25, 16, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),(m.upC 24 1 [26, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.upC 25 1 [27, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)),⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 26 (by decide)),(m.upC 26 1 [27, 30, 58] (by decide))⟩,⟨(m.upC 26 1 [27, 18, 10] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩,⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)),(m.upC 27 0 [25, 31, 11] (by decide))⟩,⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 19, 11] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩,⟨(m.upC 27 0 [31, 19, 11] (by decide)),⟨(m.upC 27 0 [31, 19, 59] (by decide)),(m.upC 27 0 [31, 11, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 19] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 19, 11] (by decide)),(m.upC 27 1 [26, 19, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),⟨(m.upC 27 1 [25, 19, 11] (by decide)),(m.upC 27 1 [25, 19, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 27 1 [25, 11, 59] (by decide)),(m.upC 27 1 [19, 11, 59] (by decide))⟩,⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))⟩⟩,⟨⟨(m.lowC 28 0 [29, 30, 24, 12, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide)),(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [28, 31, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 13] (by decide))⟩,⟨(m.upC 29 0 [31, 21, 13] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.sepC 30 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 28, 62] (by decide)),(m.upC 30 0 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 0 [31, 22, 62] (by decide)),(m.upC 30 0 [31, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [28, 26, 22] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 14] (by decide)),⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 30 1 [22, 14, 62] (by decide))⟩,⟨(m.upC 31 0 [29, 27, 23] (by decide)),⟨(m.upC 31 0 [29, 27, 15] (by decide)),(m.upC 31 0 [29, 27, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 31 0 [29, 23, 15] (by decide)),(m.upC 31 0 [29, 23, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide)),(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 0 [30, 27, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 50] (by decide))⟩,⟨(m.upC 34 0 [35, 2] (by decide)),⟨(m.upC 34 0 [42, 50] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [35, 2] (by decide))⟩,⟨(m.upC 34 1 [38, 42] (by decide)),⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.upC 35 0 [34, 33, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 43] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩,⟨(m.upC 35 0 [34, 43, 3] (by decide)),⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [38, 44] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩,⟨(m.upC 36 1 [44, 52] (by decide)),⟨(m.upC 36 1 [44, 4] (by decide)),(m.upC 36 1 [52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 5] (by decide)),(m.upC 37 0 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 0 [36, 45, 53] (by decide)),(m.upC 37 0 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 0 [36, 53, 5] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),(m.upC 37 1 [36, 33, 53] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 5] (by decide)),(m.upC 37 1 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 45, 5] (by decide)),⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),⟨(m.upC 38 1 [36, 34, 6] (by decide)),(m.sepC 39 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.upC 39 0 [37, 47, 55] (by decide)),(m.upC 39 0 [35, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [47, 55, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),(m.upC 39 1 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 45] (by decide))⟩,⟨(m.upC 41 1 [40, 45, 33] (by decide)),⟨(m.upC 41 1 [43, 45, 33] (by decide)),(m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),(m.upC 42 0 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 0 [43, 46, 34] (by decide)),⟨(m.upC 42 0 [43, 34, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 58] (by decide))⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 35, 59] (by decide)),⟨(m.upC 43 0 [41, 59, 11] (by decide)),(m.upC 43 0 [47, 35, 59] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [47, 59, 11] (by decide)),(m.upC 43 0 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)),(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 59] (by decide)),⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 11] (by decide)),⟨(m.upC 43 1 [41, 35, 59] (by decide)),(m.upC 43 1 [41, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))⟩,⟨(m.upC 44 0 [46, 36, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),(m.upC 44 1 [45, 36, 60] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩,⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),⟨(m.upC 45 1 [44, 61, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)),(m.upC 45 1 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 37, 61] (by decide)),(m.upC 45 1 [47, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [47, 61, 13] (by decide)),(m.upC 45 1 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 13] (by decide)),⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 45 1 [44, 47, 41, 37, 61] (by decide)),(m.sepC 46 (by decide))⟩,⟨(m.upC 46 0 [47, 44, 62] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 44, 62] (by decide)),(m.upC 46 1 [47, 44, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 42, 62] (by decide))⟩,⟨(m.upC 46 1 [44, 62, 14] (by decide)),⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩,⟨(m.upC 47 0 [46, 43, 39] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),⟨(m.upC 47 1 [45, 43, 39] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.sepC 48 (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),⟨(m.upC 48 0 [49, 56, 16] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),⟨(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨(m.upC 49 0 [48, 51, 33] (by decide)),(m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩,⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)),(m.upC 49 1 [51, 53, 57] (by decide))⟩,⟨(m.upC 49 1 [51, 57, 33] (by decide)),⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.upC 49 1 [53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),⟨(m.sepC 50 (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [54, 34, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 48, 34] (by decide)),(m.upC 50 1 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.upC 50 1 [58, 34, 18] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 0 [49, 55, 19] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),⟨(m.upC 51 1 [50, 49, 19] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 59, 19] (by decide)),(m.upC 51 1 [49, 55, 59] (by decide))⟩,⟨(m.upC 51 1 [49, 55, 35] (by decide)),(m.upC 51 1 [49, 55, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [49, 59, 19] (by decide))⟩,⟨(m.upC 51 1 [55, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 19] (by decide)),(m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)),(m.sepC 52 (by decide))⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),(m.upC 52 0 [53, 36, 20] (by decide))⟩,⟨(m.upC 52 0 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 48, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 21] (by decide)),⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 37, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩,⟨(m.lowC 53 0 [52, 55, 49, 61, 37] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 55, 61] (by decide)),(m.upC 53 1 [52, 55, 21] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),⟨(m.upC 53 1 [55, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 61, 21] (by decide))⟩,⟨(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩,⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩⟩,⟨⟨(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),⟨(m.upC 54 1 [55, 52, 62] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),(m.upC 54 1 [50, 62, 22] (by decide))⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 51, 23] (by decide))⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [53, 51, 23] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩⟩,⟨⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 56 0 [57, 24] (by decide)),(m.upC 56 0 [58, 60] (by decide))⟩,⟨(m.upC 56 0 [58, 48] (by decide)),(m.upC 56 0 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩,⟨(m.upC 56 0 [60, 24] (by decide)),⟨(m.upC 56 0 [48, 40] (by decide)),(m.upC 56 0 [48, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [40, 24] (by decide)),(m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))⟩,⟨(m.upC 56 1 [57, 58] (by decide)),⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩,⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 48] (by decide))⟩,⟨(m.upC 56 1 [60, 40] (by decide)),(m.upC 56 1 [60, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 40] (by decide)),(m.upC 56 1 [48, 24] (by decide))⟩,⟨(m.upC 56 1 [40, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.sepC 57 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 49, 41] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 61] (by decide)),⟨(m.upC 57 1 [56, 59, 49] (by decide)),(m.upC 57 1 [56, 59, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩,⟨(m.upC 58 0 [59, 56, 42] (by decide)),⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),⟨(m.upC 58 1 [56, 62, 50] (by decide)),(m.upC 58 1 [56, 62, 42] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 58 1 [56, 62, 26] (by decide)),(m.upC 58 1 [56, 50, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),(m.upC 59 1 [57, 51, 43] (by decide))⟩,⟨(m.upC 59 1 [57, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 44] (by decide)),(m.upC 60 0 [62, 56, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 62, 56] (by decide)),(m.upC 60 1 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩,⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.sepC 62 (by decide)),(m.upC 62 0 [63, 60, 54] (by decide))⟩,⟨(m.upC 62 0 [63, 58, 54] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 63 0 [62, 55, 31] (by decide)),(m.upC 63 0 [62, 47, 31] (by decide))⟩,⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 31] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [59, 47, 31] (by decide)),(m.upC 63 0 [55, 47, 31] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 0 2 (by decide)),(m.conC 2 (by decide))⟩,⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨⟨(m.bitC 0 4 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),(m.bitC 3 2 (by decide))⟩,⟨(m.bitC 3 4 (by decide)),⟨(m.bitC 5 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 8 4 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 10 5 (by decide))⟩⟩,⟨⟨(m.bitC 11 0 (by decide)),(m.bitC 11 2 (by decide))⟩,⟨(m.bitC 11 3 (by decide)),⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 12 1 (by decide)),(m.bitC 13 4 (by decide))⟩,⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),(m.bitC 15 1 (by decide))⟩,⟨(m.bitC 15 2 (by decide)),⟨(m.bitC 15 4 (by decide)),(m.bitC 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 18 2 (by decide)),(m.bitC 18 4 (by decide))⟩,⟨(m.bitC 18 5 (by decide)),⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩,⟨(m.bitC 19 5 (by decide)),⟨(m.bitC 20 1 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 20 4 (by decide)),(m.bitC 20 5 (by decide))⟩,⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩,⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 22 0 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.bitC 31 0 (by decide)),(m.bitC 31 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 31 2 (by decide)),(m.bitC 31 3 (by decide))⟩,⟨(m.bitC 31 4 (by decide)),(m.bitC 31 5 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 33 5 (by decide))⟩,⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 34 3 (by decide)),(m.bitC 34 4 (by decide))⟩,⟨(m.bitC 34 5 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 41 1 (by decide))⟩,⟨(m.bitC 41 4 (by decide)),⟨(m.bitC 41 5 (by decide)),(m.bitC 43 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 43 1 (by decide)),(m.bitC 43 2 (by decide))⟩,⟨(m.bitC 43 3 (by decide)),(m.bitC 46 2 (by decide))⟩⟩,⟨⟨(m.bitC 46 4 (by decide)),(m.conC 4 (by decide))⟩,⟨(m.bitC 46 5 (by decide)),⟨(m.bitC 47 0 (by decide)),(m.bitC 47 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),(m.bitC 49 1 (by decide))⟩⟩,⟨⟨(m.bitC 49 2 (by decide)),(m.bitC 49 3 (by decide))⟩,⟨(m.bitC 49 5 (by decide)),⟨(m.bitC 53 1 (by decide)),(m.bitC 53 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩,⟨(m.conC 3 (by decide)),(m.bitC 54 4 (by decide))⟩⟩,⟨⟨(m.bitC 54 5 (by decide)),(m.bitC 55 0 (by decide))⟩,⟨(m.bitC 55 1 (by decide)),⟨(m.bitC 55 2 (by decide)),(m.bitC 55 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.bitC 55 4 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),⟨(m.bitC 56 0 (by decide)),(m.bitC 56 5 (by decide))⟩⟩⟩,⟨⟨(m.conC 2 (by decide)),(m.bitC 59 0 (by decide))⟩,⟨(m.bitC 59 1 (by decide)),⟨(m.bitC 59 2 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 59 3 (by decide)),(m.bitC 59 4 (by decide))⟩,⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.conC 7 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),⟨(m.conC 6 (by decide)),(m.bitC 62 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 62 4 (by decide)),(m.bitC 62 5 (by decide))⟩,⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 4 1 (by decide)),(m.pairC 2 1 4 0 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 14 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 1 14 0 (by decide)),(m.pairC 2 0 22 0 (by decide))⟩,⟨(m.pairC 2 1 22 0 (by decide)),(m.pairC 2 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 25 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 0 49 0 (by decide)),(m.pairC 2 1 49 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 1 61 0 (by decide)),(m.pairC 2 0 62 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 7 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 11 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩,⟨(m.pairC 4 0 14 0 (by decide)),⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 25 0 (by decide))⟩,⟨(m.pairC 4 1 25 0 (by decide)),(m.pairC 4 0 38 1 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 38 0 (by decide)),(m.pairC 4 1 38 1 (by decide))⟩,⟨(m.pairC 4 0 41 0 (by decide)),⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 1 47 0 (by decide)),(m.pairC 4 0 49 0 (by decide))⟩,⟨(m.pairC 4 1 49 0 (by decide)),(m.pairC 4 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩,⟨(m.pairC 4 1 59 0 (by decide)),⟨(m.pairC 4 0 61 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 0 62 0 (by decide)),(m.pairC 4 1 62 0 (by decide))⟩,⟨(m.pairC 7 0 14 0 (by decide)),⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 38 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩,⟨(m.pairC 7 0 61 0 (by decide)),⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩,⟨(m.pairC 11 0 38 1 (by decide)),(m.pairC 11 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 47 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 62 0 (by decide)),(m.pairC 14 0 22 0 (by decide))⟩,⟨(m.pairC 14 0 25 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩,⟨(m.pairC 14 0 47 0 (by decide)),⟨(m.pairC 14 0 49 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩,⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 38 0 (by decide)),(m.pairC 22 0 38 1 (by decide))⟩,⟨(m.pairC 22 0 41 0 (by decide)),⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩,⟨(m.pairC 22 0 62 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 41 0 (by decide)),(m.pairC 25 0 47 0 (by decide))⟩,⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 38 0 41 0 (by decide)),(m.pairC 38 1 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 1 47 0 (by decide))⟩,⟨(m.pairC 38 0 49 0 (by decide)),⟨(m.pairC 38 1 49 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 1 55 0 (by decide)),(m.pairC 38 0 59 0 (by decide))⟩,⟨(m.pairC 38 1 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 61 0 (by decide)),(m.pairC 38 0 62 0 (by decide))⟩,⟨(m.pairC 38 1 62 0 (by decide)),⟨(m.pairC 41 0 47 0 (by decide)),(m.pairC 41 0 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),(m.pairC 41 0 59 0 (by decide))⟩,⟨(m.pairC 41 0 61 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 49 0 (by decide)),(m.pairC 47 0 55 0 (by decide))⟩,⟨(m.pairC 47 0 59 0 (by decide)),⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 55 0 (by decide)),(m.pairC 49 0 59 0 (by decide))⟩,⟨(m.pairC 49 0 61 0 (by decide)),⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,9395408897,5100507138,9395474435,36243148804,37316890629,39464374278,43759341575,39464439816,43759407113,39464570890,43759538187,43759800332,28589718409230,46181904453647,46182978195472,151736094461969,81369497767954,362875617185811,327692318838805,362876690927638,433245435105303,362878838411288,433247582588953,433251877556250,50583172648989,59379265671198,112155823804447,332092513292320,340888606314529,464033908625442,340889143185443,464034445496356,464035519238181,94568470122534,217713772433447,367281180872744,376077273894953,499222576205866,376077810765867,499223113076780,499224186818605,27651248174,19596021807,27651706928,23354118193,27649085490,55572729908,57720213557,62015180854,53959954487,57720410168,62015377465,62015639610,57718050875,62013018172,230917039886398,195734815412287,230921334984768,195732665831489,230917037920322,459649822396483,477242008440900,512430675628103,477242006474824,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,58794152015,63089119312,63089512529,63086891090,34536232497912903700564,178141555494997,178141553659990,169343313154135,239718501879896,204529832726617,239714204815450,459650896138331,486040249208924,521224621297757,459650894303326,486039175204959,521223547293792,450852653797473,521227842523234,486039173369955,521223545458788,21745864806,25503961192,29798928490,21206896748,56109797486,59867893872,64162861170,55570829428,32174977212080062009461,195736426352758,208931102888055,195736424386680,477245766996089,490440443531386,543217001664635,477245765030012,490439906529405,472846644777086,543218612277375,490439904563328,543216462696577,208931637792898,490441517404291,486042933760132,552014168559749,486042931925126,490440980271239,490440978436232,34536448719079703908489,244119770468490,230925091967115,244119231500428,512434434576525,525629111111822,512434432610447,525628574109840,543222907768977,525628572143762,543220758188179,244120844341396,239722258862229,244120305373334,525630184984727,521231601340568,521231599505561,525629647851674,525629646016667,516831405510812,552017925083293,31947657374,33021399199,31410196640,31408623777,33021464738,31947067555,31946543268,31945494693,33020809382,33019236519,26577834152,26576785577,22281818282,3664450022650534889795930886315,66311590060,67385331885,65774129326,65773605039,65772556464,67385397425,66311000242,66310475955,66309427380,67384742069,67384217782,67383169207,60941766840,60940718265,56645750970,302267762492004626020765883,266113224183996,266113223659709,266113222611134,257312835670207,257312834621632,257308539654337,556419732115650,547622564827331,547622564303044,547622563254469,556418657849542,556418657325255,556418656276680,538822176313545,538822175264970,538817880297675,279308438048972,266113761120461,266113760596174,279307900129487,560817778692304,547623101763793,547623101239506,547623100190931,560817241297108,560817240772821,560817239724246,543220758712535,543216463745240,279308974526681,279308974002394,279308972953819,560818852565212,556420268658909,556420268134622,556420267086047,560818315170016,560818314645729,560818313597154,552017925607651,552013630640356,218839483159155665702949095,4107749085576597737,30507002302834934255472677865918698,2317670402008590994683928187117,3723878398533908715133967536367,35421856170492501987569,290175846307156131593326835,35421892403824187412726,295012731564574974149791992,2416686261896018120986900336889,218841106616742743149580540,2476109802223759511185823535359,309522645737434884140306688,295005647204103767823323395,3367337155829698736959615799556,30506011840789485172599468301488389,25962752021863695240977312612389126,311907879299243541086212360,23909610725211147211017,2416152843,4026765581,6174249230,10469216527,36780085521,38390698259,40538181909,44833149207,3490025753,4026896667,7248122141,11543089439,37853958433,38390829347,41612054821,45907022119,129756600832296,116561923903785,116561923379498,402469848453419,411265941475628,398071264547117,398071264022830,411266478346543,402469311058224,411265404080433,411265403556146,391704363136410020340699443,31289353326164871090484,33650536567599693697333,394124871286943072905269558,33945864629959086248247,191337842970936,200133935993145,186939257491770,472847183614267,481643276636476,468448598135101,481642737668414,235322603573567,222127925072192,508035851194689,516831944216898,503637265715523,25962752060549764190503219527389510,2525699939344351588937154498887,2525699939344351588937154597192,25962752079892577304348280902127946,101210296652,110874169677,305892768649057683332469071,257527913381994995692802385,2079954478262363281442927645010,276870726549865660946780500,111947714901,86177911127,110876397912,3050432971794649084212494340441,139587144321126226558567657786004550357399794487642,3733767402735228284338795843934,114094936415,29856974723800339790458176694391136,461828554846805744978694498,473913975381508598435877219,2476177510334555939557612818788,494455678061052546466845030,22068380863841420033864592079065454,117296390357397353511685126152612004619517305622895,2476152119350389026202514690416,2476152119350389026210031047025,113021456754,82956423539,102822875508,116243075445,301056917940763964056211831,3793203039553154290014651683192,291385511383846930658562426,36750364204313750999420,20771653705709708026163038458679677,461828554846805749273661823,295010370147117758516138369,291386101679666085457367427,85080896343200216257398988732896514440,113023685001,309521760167592166357209482,28042366043830084112780,229723062631056051436032397,30550979072081988686224,2466273990020326973536880857491,110337495444,484784271504135513069195672,3819501137640591770,101211738524,37783490022612003590559,301050571450086497807700385,308304126367774272855937442,2525627403204806843238224007587,2198811231504886504404969623972,267199172274832460008264102,27747218134252147839400,2535609513438380717716632736169,37783417958417406103979,309521760131528172886528428,3783299521305122794240196153773,170161387127468202615645079795671437745,105505984946,20771653705709708188292620749050293,32616671994013257273782,470277161668759962972721591,67797605706495997883648211980384342459,309522645683378482124132796,301055294375075096216506815,2535602259293131225968621687232,309522645683402684265075137,24015571433298488652639064568369602,24015492190628864552925920927945155,302266581756288517379789252,3723877189608053071708579172806,309521760077484981921518024,170161387157184808187556202357419348430,309522645521242297663721939,111948763604,302259497323744320362975701,301056475002715806500065751,309522645683343297752043992,2535609513290716715134036709852,20771653702081897369456455469699555,3050424501049752422387882791396,37783526058004213338598,4119932157671932372313973199335,309522645737421677652578792,2416724951802412891149093212649,82956292586,3525797111177821447951515521515,37634727005355653272044,301050276302176920407773677,114095002094,116242289135,284125610047548079492993521,299846219936483630902153715,295012731672674566863458804,3723878399419406515654096589301,308303240906033340366393847,1881880445346907620353327534584,2535609513438380739706865816057,32616672055589132177916,309522645665377284733538813,2466266734841771506305476989439]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9994611226502571493618556362403522697009962442672788112002632791560798230514274582077892146284689940134453621315303227949404655330737406473943392329181108390456008259862271857997383903632304352442362415942432727984843539576422531945765633203667335705290122794749474110257060833921079379606428283572195639965367871195271089755323421331392529425515079570472370341192687674166204755601909198217515274447838600287563692853437698538848814530869969912270728335253599166911265583375474232700864661149157696458695280264497343554775093102705492514008184700806577642446540936477594353910771413891984795522291019935874950082192643866956411055441051766589235710006522462195649712060992915511924982551238188320216137810716360809234312119906973549116525403093591589386014976123568536362146040732028057562023511003010025131387334091633699492800223156016489152346025768097868742137700281042368903436299906995095818492785922829497034286476042306875093605037968689613547762243939773280139856057857478713268126468096613711392343384551299693134639744781774540176321074424686165516065275583651391228836337722453154038818790173117717621600215058502588394045597159911123883042422669285736650791939347406306610216678211646786551486248820444370085445980112471770416000217255970274034095737333869301452936021938027409691235249741895521661146290494946092267302151656131314919297977963848344692748935178443333770471943857533796840828927580026441548110188777999537585088446383971074793856148718642083527786179645045499300879122140310782393812383918329052141831086782425248126889014586012724214624538425304799029825903465667663651082933844145769194067757596478958303505857367880588087171324942234685823465283443509030765603828725247262933728238028110827441527703161807130098915762022526877592015732188455943079709609007626142834835928409658154442114306655085296283837130029052891186968890027615844633811242509513549534650398545102357175438720713054809711069615716915573285552380414315285906596628552887379578404736626707917753597696585962478748056354229901903474365740193483520496435787945608844563124455680034829340642559121085985840836192415627264522536650829543133940331719405406065399203507927492387911128821697032910019467155996580730701387893923450999129365882686631048698160293299085338472099017738862338215842017329566900430426767998118546798299002277527166727630837467897820287130681002570584159198226572640622544507381884617397874627934985045263676648874122082837354643988275298983718962726628577175896451289424194733637483194592200422686150974120076530560504455494752552495848868217974830695678778448420837146139573775887649897327167265419139975392089181135945066943681663445091729060815553440131593513674801228827153090853276080147642495097707641025435691391608109768733905951891817761456577063937383872438034841072513668577975352375651247451445465951704963964539566135076594929900409956729095346221255657060769013852069382766149908781933920650000140417367990465905426851676175797081715459597879720960598733567231076764991793486427946520296506879893562005354847605283798126372996374194202188244070765316149378611649486736018014936693384374823318401574830511264644594205314735070027432665190989055826528199921071705621136023351294004186593645574788294805801593395405144714968052457107783891364701371923129310246239728681652544215347278556975960871686869004694147547773176248452498762595338347549680168573749420515135108589007579083506776147871799223267386854121829566682520809320421770331648820202848759276827539005988439127287056818446751865000883003692071131934230506891503957406808194517605885713066741733285234882609407623491684329397536753009853923886596835700257293989176122466857462215452114553918745844199092902591035097970910460022844159235106701738981956704605062934028849529287106570928637779757817451074894660893584422674486299770502293181686059394975516738881911484809770882125837309795604954357196202376356976730735187917106212200045887214365899281290161551056034429624968984595817609436741419896660005820186054433047125155121947934696520601201105271672546100574076659198996058151841379972277273248773756744835152264224250719783181839421066739148627207279857297140400484558119408273152294954650517633767900459673025377282098386217822573761292836763935476902106621232656798614136678036010021940755175697577871184663061521463628723545648647168506941211510719910910560829442)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [302259054529800367040696832,2535609513438380752900200043010,297430878405763610013012483,3050428136091370625695795515908,309522645665335495506235912,24339961177118580650671964993720843,2436495720376259463441191571980,36749283289814641971728,302259202175839138057359890,309522645611292299977789972,114094805525,101209903638,3733752895034952956849879781911,2535609513438380711117683921432,309521760131528172617110042,304682365432396756484657691,302266581756288516842918428,304684728327017047777120797,307104350853677382243488287,309522645611314291016176162,304685908918637765188424228,3733781915305984538622387294757,2476152119350389026202514788903,36602664210315653419561,101212262954,29856974740725743986936144111047212,696982703330798953933988280747377105998385,308312391481982579375968819,301058836456188620449813045,4594126867935236666,70456386216624323759461067773664432702,309521760131547963826410048,372358007887384040822149698,43204940494870398008804077117526118980,115170382408,94768239177,37783526084388465644108,37783526090996810486349,461828554846790351815905871,37783526090985535410768,3050356800613450062417428124241,3050356800613450082208637424210,37635916008439206875734,30992789678531565876414272769593943,30506011840789780536677421177147993,479948568225676996370371163,30507200398640320596599042828145245,301058541254246842370396768,30506011848043778176238361639555687,101210690154,24989077512599129068293976579412587,250275244286140389312664172,479958604479581744309408366,70457359891139638563532955323616924273,110873776754,86177714803,3060266366442401038075685769844,2535607091158820206273231884926,309522350067030755425424002,115168023171,3733781910583005487027845075588,116242682501,20771693327045848601883083359392397,1938453072505124126963317885607733932200590,302259497341767518455141012,2535607095586705433272448357013,3733752895034952956850416652950,30506011848043778176258149627237015,22717170333583424789525594194350744,3783299521304960605267365434010,114097164956,4209150892753042071183292895901,29856974740725743986936139279012511,115168154272,2047375332365407694500056957029573159162529,2436488466673677722497690833570,2416686261896054156380989067940,691534197451419366315262964140858274222759,195868859424670205243167400,1125519958161708513992555625726369844538479497507017396,3723878398533908723922275439286,3723878398533908688737902826168,30586745259800272914017127693324988,309522350535497500080345789,2436495720376259463445486867134,115169989315,30506011840789780536692826153063108,25962752021863695313052498836361925,9367379085993875936316811255919705040888345198390640874186,2535607095586705459660727423691,170161711735163214244098095915143828172,2505857842670381072627387765458,6277859094678764403251995015768536875648668255586526466787,250275687008068527623017188,301050571432061101766021861,25962752060549764298616000473764583,253892933046530587658666959617190630120,102821303017,3793203032468739777818262508266,696982703330828645146361929322973008728813,2060125676673734074760981287665,3783299521305122770042350047986,31289353326164871647987,30551069137479882511092,2050237874166209457246847144693,30506011840789780536712618435154678,111947453175,86177649400,3179160593728676871368181158649,298640689452888005488022266,309521760167611944681116412,113021063933,86177518334,250275244286140389313188610,36749337333016075899653,2079965361398698948907810525958,30551249347444801999623,1361285003911588821755758642704702082323208,3050424501787622185336264856329,766323411484151471408113019719216650346793342097036072,37783525989824021271375,309515559953661248684462994,305885979580639835958940563,9024100083378236560057041615994478998320871423398176658331,305885979562621034839184298,37783489961027002373035,2047308877375473916229296494154998328595374,766323411528774744533174457467837235916808427012395963,4522069273895375826,28272343706908842000037624792771464500157288417048359360159006106534056959]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2244819171493087253614090688400013015920022175246008491686572907333646287348708327229370922576025280495114267279690381399620684590221219202521319761347291479773489960775059628245230273382849201440892217920381534501583952757853303877700554027963372791384259012381146399230054025984559686541334319185393943343170090821576429814422099349946391048484086141666228861774055261820534044016453865132642652188872912776776875583091744683239319356917475648758173433020850527864571951201830798216573773657340924214650847624353157514886193929378783801063615845715310328199839118410096524250305434047262166945172177186754975230939137469409829692136299455313150681266954514930683382240668705759972073994804605951547207985688917118522000401757655826551490633229054145674351677130935819386131725117807777341516966635420279156282898072551582315511216476050685319827991893643590951840208385175643450513680062258442437692656520425850925410026126263149046768485061907045004047955102213650287390830530483964907820335832216734410680388104956570119256999520188069430879439763442060516085305143382589703616357842200313639214878331430192848463729318508384942503392846268791394469520618224506759260238762439656367208247930544206518754010466594679740885449581034860286800045425686832849401540351806386037125678207852609365624600333097756653524351931425604620139157372186784796699208844232895645393098004016342802730268487034007257764385145686169203003009734947795288075745742583739027194358703759158412029382469755236916941527727867475584393289492073733515311811662880962310135451650342358311911573690747337071331803746184175983462763468324768159832950653481611636406593283017099374675439267582171498599187201281608478528923769456930103342563568248432679313464588793777039637153734974642076533562573332206690019206673197944501776621849771186222656895617137585007550614387303525839510261841603618724858122116067277038673955585186453087929104864654796317959488499689135072438338553126097049314534917753105467158909326156778030390314132958720804181923499460666551435904602671311965086662284937521897265278103749169043078663146223105439695476621071680178444410427140568876734877666005563950831235545338507748207993924699678923690637414244066588192642547992284734014317111638910820354931462779600352615966448458652353208674946532077809332317025419353296435356372286990838329489253683057045185807885420063217038983582908216032086234622185117101664215374009547533569753808412771607425964379628331812379357064544402219539445142197446580592314642467277009202189004986220719925784438530947842784642838477027193999638915199475381648133102061696642527715640353206269519867914368618742681403047143443894251598080508383798067728074054880385804055870474442864154637256738354304016620801979629415247425040588524697190370190910342726531016372173646942510157259149399556808375714580662985789478488666804975818068670970175667794255569812164535169850463350643657529215025382317355428278833128869630581477544519672731964400667379729434560723040688217919845717050028453583612367019081099312916198523724139247721464494547708377287704573200334300019159787292757495057775188197006360584918838847426686137237408568367723597309521422917245407259049081076498472299813724086081340433652070247322853874781439663993445490412032422403151709909181298684336114542168386062166)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [114094019584,117296925733169146948531664077082169162117380805657,309522350517430315079472154,305894981663805400258057251,110873253017,3179143669062061910572315120795,6277847106710736762757417025374207152619628762899141661862,305886274800611405979784360,4209121870120538982411143484675,302259497341767517918795134,37635087293327184106882,305885979634683029876970883,302259202175810550217938309,766323411707186153298314066747123377873324219884148103,25962752021863695240977312612128136,109799773577,461828554846790343225611658,309522350535497504375313803,305886274800611405442913676,35450159900988809144340717705978819135650088524370260978639255784564102577,2535603468070710108956554991033,2535551471272553717915823674813,2050256010710303439589226714558,24015571418791378817272311907096000,24015403004543193405155310282773953,3723878399419406482655862363586,137590351748323795160194294351108806087,37340191642498689406415,231607039633517260330732881446750671922561341382015146034442082667361859671551]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3229553302225103064523721829050224222843635385946755459987276784919178395172623561310594860125190681131711818420809845072246962656944142032462053456596198023851847474002851321910285221757423170029756928483716322151123751134026487746166315979473482463231812826299905823545469919840685092979565400913765657570430300966861661947082186406283561820704279351391718841421276771445961155822926172513022433286876280726588582188203733274226956524820504358150951689532067296967668083207685679320804765928178066769342176203410968659626782466166066512381464221514228479379896781721444070266901196642477958674346311899360239355928558567851130322967382262326295619258719474437275576376090419974901058040116905325297209896557697213109773020977281143033215043852895703675126460076471075671976076412757575905922670125095358627428240428163645716193276044929108304126119684588495173769040896310269247517624317736097154777023991838726675462527012450163407288602874675719417187112589053691198806674222257000502067014957305379647962504726421397298415830376604557110203810729247368371499235621405138147510223307693439285177190498445481456172422834510493361068307692684062094490504656597448047760019689785877854082865840953249170578286796790320966709265110432102882738612936447262415421919066380925255269223313266478245332634748214202295535955497105280774161839470653955383884348689914806180388924326046965672630462801842566276790726552047144649113009151983783252341105570724602502671903168990014323349735469873382963549073024470184803373236542810735791265587708164107247480358452852257433434250131693582926379838257509598636753707937530637289778380916407502684183244583454893564714705205547111121702746571586566483980056270851466052938592679390988925295805848852225024650404629856089737578264048672369464128323732366823983836728612738850858086976769900255381270708653534555476190640811377115198138176993261664132992019010866831589635890916242365272362410274044301930966741432083703612847490854625548798762629634481243877618029287785794924331124211572436994949527345065270678495951683144601784786310932295650032828486135234772059673985168462304161852176964396086128358519261844796568020883306798865345939374362072814192680552906694723451868912108080208689017251331658450079949935353444040169376404842708038904264790357341480345597148703894344253131795041381772822096014123339772349541261909491026614735729361532284386297622304672973659021432500100831233738013692501150100580518119974704569019339644293390626302875014915330632117333313667964010071899834952902307516868765945752235322402487394524271880786636609485709421153437226740012784065521848998042405137099623500878848671729509873490648334276748699461124436983469998391807520454035584265625882310058906707374445621837633589387740219640722052643202491204433769314033692515340088701006388339344104792201037981525614507560007184920446299903224428894517659039661398468932221814194282982324586249854542)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [372366714822651027402135154,372367305118461386107786867,16795697239738805452754601124009654,3733781910583041515824864040645,295005647150053944082470599,2416686261748444168401519417033,116241766090,30506011840787714231125196656088812,5397335743342004957008384139956039195459458840,93545338343162372228798113520454710141521323398987,93545338343162372228798084501364036087857563342669,36749283289818937464691,93545338343162372228798106266899792453746275162021,25962752021863695313052503131985830,957903258379523698846195690053445195156477271879227309,60266454482884565353292346367540451356655053759589597683423161,41524357306889981153308836894367254027157988514285096582528924096042145728,388084079850297972158830529,85080896313544063617944993504364599234,766323411707186153298313908238809668620352563677796339,25962128096456232452713947077810165,60266454509827348037487541664625381247780470159570169670965247]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 359270097971845749972313409436311790155132525577340710424742431308376847647033810632342036552906331463523298509632411317319747724516081732931767417692605485386035970981148134641976549826541076323182054477420803601550074307009692902586089533231292256637048645762380721021204400672700266333788723393309184041732913032903740642600616220610601151731823902827011355978412340765031328010445377454576771774329530414625163428269942306233033370824743699957903332531566038098412050493239866775341824838500264941021475820893157122862511175138586095862135750435777145490167624133753624224686625054850037977521984755151530987494848806493507229857530956189693668611713986762419485905048707777207673560299043043366408634180818581990432068323240006335812113865681658292051082837106074935830650625288617166975906990030249848599733531137931312845066978578465061542876533717679359780180675371964976996418844741960707650694199475317272242818107675714593821608577605579936882830132731225388464275992699691023638805140879483070357625796989795624114346209251302577294518380349866802931630690368618945884434963203764281013341424986026976214080077194868459831438654301154680004071787132702209524904485642375487954184335073833631612075160982721552838642612074940111492245776149017990750030161530789366970057075330496005748256832946312878520671227117339867304635767898257270797435716731009088703911931079761796465337488618220497248008233172798269475673095307179344879806298221061919964069171858454386022400249531894713220382517101344361007049321630251376194333550811994157656984620774828182246503211243242319613144950597767397957373438144516850914659866318408253144048284714379157225572237773640430916789642552779621496015917401775260738484851736269771521403512876709417542724480188352596245504850131541319574475784656470661933804228832893163061527480942197620460645855496844603339593087861261117284281948746423727854787997053191835241357285621793707777733767358929096476959716148444265000714904081557340360086688939529462684560160825867734695672131843023431402934097001890309810754357836673577076629501321969965822490496142944575846418475837987214714148316392777369351622829663063843640780657662268146226079064731063443272485958873682475133220406076197643093216746235653660465030766682470767601239414400310278454536631084172499435408956462279282128453418168253304903741544470783291543421649411159135454714111249240630101848432282662063247713298957850010816341939083990983733144418960438138435893174206601838559769537052659761182819594630994111202378986370275719797410227619407697499630071625737310277402148263084165083356068609205798034667367323928523237614419227786328013011505694429217792261430349066520552935231902820525263278544424961889705271926500160558724216608718872142085035923373186224939089707307864131898009578777745841563295670473749236397688573210244425478442032)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2505862675569808703868814104687,309522350535497500080347251,11419108684468063016210703674482914558284699767,34831632655246777522297,3050424501049698372594478258299,111949289596,2466271563903663596975080740989,3624823851101936661010415196293,285340734711801393967175815,489630011036498777707059338,32470161148251430590604,1377629194593440915545604265296652741777549,25962752021863695096846731642181774,2047375332365407684828060050179816663685266,454574999821002989960435862,304682955638110932312692890,3783299521304906568672933288091,85080896283817780883480220993607145628,10304662526724178028491843487176862,696971400267890731298734947268478200387744,116241963169,696978714916565614411619260651752140183723,114096773294,19959772940113096557003625862895793,23909826915584906827955,297423793991242611088890036,302267467254038449236809910,231611788749526367284397048934475938184600210056343015455401526544512048208062,33649779844097590302912,85080409535713575534448343484636207297,85080409535713575534610490663407589570,35420667275173707651268,36601258895891119216838,23909718829193849739464,2476109802223759500190170061001,166172485690399667443894345174160054477,34684040540910610684111,33059484033738884520145,1361288325845743537990507529104133618473175,37192743608169986169048,23909772878986988361945,32321614270791040506075,256314707179050564649097436,297431911243254763545630941,25962752079892577412450068075026654,37191554706249824999648,102822353122,32026394321216353147108,37486702611429177891046,470287197922664710911760616,2505892906980809658449489991915,30506011840789780536690616122513644,304684728561435151883966701,33060384698677232179439,2003750077656779931326366694958434069289203,51428123567027524795238048576572977622346401544912968252430580,51428246145719072950234793206465807039394454553180321025923318,51427902824808628165427348746924512985370594310320841127401719,51428246196610387731173304388190793201387868671142989122541816,51428246193615405322466989994816906925658279511926177311004921,51427902914614251363362717725082825256401148914362808184117498,6277847121326288381175794462811291879234179636147831216379,6277790239317188053101492245846681353319983872339275454716,51427902869707785519728870412537491761826361551706547815749885,51427510547859457323582781199892774890986317558401672896878846,51427927416582145507391806418120685281191387855776267399108863,51428123576011376341165676286540160520766891054383906900187392,51428246148714055359060889651533024506813906686057550953355521,421299188604413390376393072645299885990323097488953915851928803586,3451282952444850801097518411436279268488830948023715304180531361782019,421299991901754106350060670745643351441019402726980344787631872264,421299188506336668185221787032177786613094520844855738971746244873,421299188604413393664414922937918621651480036195756469763360200970,51428123599955156684303291323702234592767504049232425776355595,51428123567027525731891125651280863570988462787262166546553101,3644650234838908650420291541263,85080409446555291025279223808734009616,33945143970446965807377,34535439789602838223122,31583672463447323908371,29517817253581004347669,30108185121534821669142,309522645737445879256586519,36750039967126250625304,36159672105764133968155,31436639013189729229084,51428221709596941128815125313968588836718560298533743328794909,302259202175839138057459998,340930363831955191593769247,442485446296811935570008352,360275538129070279925766433,442483380261475680100227362,336094070185619924984600867,319167042135229309839874340,324003335781555780356020517,355439244482743809409620262,423138205676134613663029543,272040779628476411782601000,308303831273901288814713129,2505817944724565500779637283114,295005647186089374683273515,308303240906033340366493997,279289906697023172663089454,3723878398533908715125376588079,3783298311641415378067088447792,454574852247050402700892467,493256788495342665231178036,4278468282136083506145896503605,4090301396164705704361229621559,4248709354123799555275068381497,113023031610,105504414011,105504938300,105507100989,475112864947218479671548223,106577566016,106580187458,484794307758040261008234820,108725049669,108725836102,108727867719,489619974782594029768022345,489630601404366731524512075,109799250252,109799905613,6277802213400281111150689333621648086671998104669852571982,6277802213400281111150689333621648085491406483952441268559,6277802213400281111150689333621648083425371147696971487568,6277802213400281111150689333621655340522063697624253634897,6277802213400281111150689333621648082096142680896284498258,6277802213400281111150689333621648084605962768414382790995,6277802213400281111150689333621648084901110673593735616852,6277802213400281111150689333621665011928620614657651284309,6277802213400281111150689333621648082096142680896284367190,6277802213400281111150689333621648082096394926456957081943,51427755732175102862546447021028551031955174395726889760004440,51427755762111772186053660447210388795542273032575088669792602,51427755732178026401060772328021617894263722077261730139117915,51428246178643781390010470177145956118899012354877030090971484,51427902899642627430906197907411874449641586393235699497474398,51428099059071858264680067775831349689217089735958527074408799,6277856096043270713081909510503062415650004924856744057184,30255578934535570725217,34682797512225863113058,766317930897634753647068775897213509758259065555032421,36602663928806581246310,32470161148247404026216,305886274800611398999710057,421299389398127102664160592867723295821385736128388041010163521901,454574852247070182097590639,1198451700629332496592531134835,2505892906980683546669371758964,2505892906980683557664488036725,295012731564541987458783606,295012731564574964215748983,51426725805370768604174645138788600695402482944258838814300539,98525485439,6277790239317188053101492245846693445972380928193580013952,51427216215916832655488371490573026136185682975526670734498178,388084079742198385351596419,2476148492572930182314990344582,3819512132756707720,2416735833167861145145346496905,2476144861072528324441068771723,6277802208284490140829027963259162049364517400097987008908,249913038346299138246847887147439757711,302267467019820483630143889,302267467019816075650636179,1377629194593401295419422526826369738512791,99064256920,2416739461273719753907621894555,80271874460,2476109802223759500195002423709,308312391481982578569746846,264782796933714012697237920,295012731564508993519983009,51428123567030448913571749045362256072939641534488370459482531,166173297343346817027320409715485776292,160190797717480926928280161294508759464,309522645611320888086337965,85080409565402373451361176314947869116,696978715322273223973710376501422668945854,28883300214535773545715035251448255,24015403004543045831202720606362051,421293362178840938780296718234367878268004944496540903038778644932,3723878398533656513547049146821,277153449228916991009379161167478528455,31583672470044662274504,24015571418791378763220315990956490,2416745504574418062178744146379,3842681951956134581177951197644,309518217960342649125509581,2476148492572930182322506865102,29856974723800044570495395517995471,24989077562165678022353925388540368,2436545287220307378776486648273,2387020430027524740010880670162,279289906678997778231400916,51427510547860553449810779377081427654610854770666414846286293,421287737797597336405666301919338584394252289640968681093378382296,2079965362136568718453262359001,30992789678531565876379088396982746,36306615475246240864732,363895527150081636599208413,82955770334,6277811198713105646878580491062811840801272993634330122720,37783490024808610929122,309522350535433726526888419,305890702469599640033040868,3060328028448395935792596392422,33650626648388334131687,307100218566825491315857897,3109858921414632362678089488874,304674986644565520563870187,37783526057994817870316,2535605884888971500864774478317,2047343430893508856518516177117276456229358,2292346735076584550212145894468149568477679,26043881727984345999176293940337139,3050424501049698372588841572853,357857391305911442713319927,2832520458062155433599218326009,26043881727981984815934859117730303]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 425323949953255839065322762909736641851524254924596911872590745405557793559722532259770947455161587120001669091933974107111404431651278387588026298424392827952560197614177690754108160170652927485715848273198301949860377069695883582302048528953182914155545920455221121762682763143589419154215580356622758931382973782392627720943907999338344202085717174504590436801528126881921494469074712309455500543984198841806056561194827792863674194292134683542604386857992753428264829401809563970885724220755143641193668419957341441839586220056786993499477826529328036144385381912627985983268583425108404673885251897995990571080408155059229646155879992738766130504303380469733149305513361847368396173698690542240900025781228332655056200892143326807859758803157841496697372611921035372373499170206724476027227125111311271339344666023046555785289175002577316846521381648037885626588551157888558782729011974369371216705853964710170566907682871495774571723598949893035544354290701558939512791193995716232381297924190248856974445550787912878240006693960598629168395147974706503410316077789211668247885632405357752173975748584833086080606501016080282656399452507660076196467073950516058341367449322389478350346785858558481356120822438323806152497512432896497157565462049541601841558026308973268810065902776713586352857668773022768913030514593414738062112392961822131682495104178934556392174485389279299887920504570548029745320099080913168991131092100927782356303656070702995084145302934968776510256024360985870507113705889953538384067038401193481142922342779583850018356372883411913624569708825511978283224941209903801331075448190070708734302520308382010628843297375466295040617095399647061998762434442375868803697455112757680445792494742210411612255576040615352142010083976877651590567997096176486507780514257008240048159369507194330261973632757668372708456604430175412918746328739224567242710715519743548682517601691154144515691365656681222384010898078368705228553930767313152825251408703876852612664526483472500944568430328606263999694264582959170418748857125817597189830602180676751106571126038671459961318419703935152700368658745064053682572573798036947738028193232299785217568120912123897552122217699622718317368735272799605820195274697017062305641362502042597699340253471892531040306486829873800780208154141801460457845063626379193059525306926497167361997217593554139201134105208390223734483108430782760720015525485167355592580085751537671863099595361942529238025964506397371983016016316936852578526533240106871521965788708126957002085699424200058966065027762220147449258187993375783181563155604174384180824467275038670160578469532085338603239196421827461286813572175134539317326858470007967965322843706895771337240650307061987423671776091850494741896944521559736267186612763621183381565058256338484689802956733157653352703859954810086525198076392576200501817191663660711031014162285059705189093373843535908875169359644637888243869580472785426614715726597053547240213908595962470703970522010257255386532051055881674385282810680372814547431465790159569979761378830399969714926120156559048082962133129545570542583179846204008198073237687953842038803054389172009421334980116426563810542903704374901381646676893753543094697595578564107587723525874198407076240608355118853426879652718131485496833168278635330324845473712354586095622541780777981148238765080442276624984565168502231651923679065957627026996369478347642836507917356249600591553233658982056048134669392244797304444425440345361247816231125318348728949669520984815748521156429694782583669967126380408204547529739062089191762428836723850890451524928206440920519357156040666890428992056706068870804295239042271836947988534687148416474230240106545006189775766840642407859039683586699425352863282105943421)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [10223433859156517706547049635322369,1125473186273193690495435806302118689965776031868656135,309522645611320897482627594,3733781917667456045622029195787,4107742508908419596,2436553755900015493231129434637,295011108088942715088804367,2228552016921805903403476982289,51427510547859456342328213728123652566419026068926300249430546,2535609513438380746312258525715,696982703249649489134168797521465664576022,295012731672674566862412311,32911838036754411624984,295010370201160965587343897,1350403942564537833399225782042702287706652,276876482852898336196401693,24096770406033785638477357816879651,36455018197933184129573,696978714185903634628921937929201616296486,766338027080393164240407629387283765193979132732807720,25962752096817538851017280992877098,3179184781248089192591434488363,297428959638095568348846638,25962752021863400093072131648690735,309522645611320887280114224,2179001774795568621825156586033,302259202175839141010315828,2535592586705766480249178593845,85080409585228759254296400410623384122,295010370201167567220513339,696978714185953157066639443543868482525756,309522645467170511610944061,25962752060549764262578405214034495,35569087794527936715329,28042438110221288938051,27156489905753658497606,3060342529211758617482721499720,2535609511666448367955760552522,227305653569578170133060171,3451284597949432654198989737889647859521069006231406992763707024775759,168822178809387606603971444087015479889,25962752079892577412441265270200915,31879811277092125317717,2476152119645536931389383809622,33208084954392925543000,264782796933714014039349850,285340734711810198651148891,259947093583189105867266653,2476177510334664067738701994590,2436561009897618968197820127839,276876482852898333780482656,24015403004543931401038843736169057,362693684952231313743911523,309518217906306064357268069,30992789678531565876414268742539878,2693894148418124077380078541418,28883300220580402643788181124979307,307098446706524521676905070,307090477604956506113710704,34093618750726335109750,305895130084535885419649656,51426725805370768604207312246013010787894966906585482702133881,37783489989615648610939,51428221706615114286535126048097578755959268286291227257903741,421299188604440320005027286752457837688956939364189987875067304576,4143813095423580801,461828407020607583086942850,25962752060549764298589608973474435,3050424501049698372593137064581,51427510547859457189778310008709036041772007922511503860996742,15543241090885778422424338657306285234337828690287573740872497199294306503854401034888,168167626293139806569753700024512584329,168167626213903181131345639724951935627,4050661917871631396599383661197,3050424501049698372587767831182,1065681701128784267321395332142932783121537472054205081,3423140386208717467,309521759915285021760068253,25962742176372263129399068762053279,85080571794990405781694210867874372260,51427657673417324798756661756670991241339843326943075197295269,51428123599958080668832520601307536504823188331446361616849575,94767127208,10304662541230549831941871387679404,222466703393909317098969774,23204334450932379557535878146890417,766339856232181174992164925468715967414882103192754867,2416716488878863553430177356469,34241282748907394603703,2535609513438380730910772796088,3451292827280049097917650396320658156367567971083241391363990406601402,35273309543754053524155,257528946742000473762339517,274454203490631046900325055,766339488760436456731570818204403260675853808448084673,309522350535433719815772866,3723877189608053051911195859652,421299991999890700417128431834566352428578590027619705487130303174,20771653705709708188323414859717320,2227012519653604516969650643044061765901001,36602664199287515421388,3451269787403884335240650467189540511705509203570890284703164243679953,295010812923025336249752276,549939509884731427354822205739844720663255,19797493857452180447155474391046875,37634781048553328581340,443686401555536114834610910,309522350535497504375315167,51428221706615112413250750635103659516937142833760151113341666,766317930897634753646825377076030343199279523585891048,28558900518836120726619945607928553,2505891689789857803518000012010,305895129976429699126926059,51426725805370768604109307601107531773717652690463979868560109,305885979526585640750291694,308303093296051953671117551,2535607095586705494856106384112,309522350373323924439931634,44214974365898902536844484252674918008472383724276,5709649621959030277442704766348045897815595766,276876482852898334854224631,20528215254729396253992505972136697,44214974365894249751705042562472903095274088569596,309522645521213711166446333,2535609513438380717724418382590,28272990839433863224074487284999221899967484913090562729731320296720603906,309521760131583148199025413,17039446328262478808116511819330506884757199622,1747775317402065271117677949745274446715661,5709682287072412713669700215611147825574091534,2476167837747515529981718928143,3050406367162404153156858977040,2535609512847994848568916417297,20771713134087214659384079620971285,37635789863667294771993,34536394557122156010266,43204940494870398008804077116720978716,36306507388855183973150,51428123614927877768843867187391978968059486859137889846205217,2476167837747515523384649161506,309521760131563365848554275,166173459731331928607828339608989145894,2436557382677474330519436204839,1938474340153056681988588876679491552418601,2535592584787124941598610725675,297423794045288006176938796,2466271568626570575564973415213,302264220284781517201021742,421295371758705467574056735604782256183781811284261541186630884143,421300193161385380657452698573673563454352202050188274619714411313,25962742176372263129407868882033459,34979170576848733150004,196734912025631659155565027779706821429,2476164203737996141722784832310,8600751901146032489903186796157752,166173459780896683008791194393155672889,2476144861367676229619079420730,2941424122671004531685369846587,37488107906035924114240,25680714304861597834050,275661652363574724636482371,275657520292902210743573316,305893063778893483495562054,51428246193615405456271461186000645774872589147816346346888007,4413800345921788748,2228552016921805903403476589390,28272909954656745032618087745196426718373592845028170036796192842732313426,28272909954657347732485343896377410317321770448389850791154297014813236058,295005647204103770776640347,421292960444323887356467395722343486068728785759115967634133523293,74445774203715786664649797383481400159,36749301299813494135649,357850307612056555664677731,227304768017763046341253989,3723878398533872664338930375527,67797524626382444011397843746247809897,213351479115658648808232851994165287787,264782501767774641478081389,51428221679674157765762748026680462941731320856340395141143407,24015373314535170207209913720806257,3723878398533818623342425709426,2436545286334863663240038783859,3723878398533602450560311925620,25962752079892577376412470936083317,297422760865450700576889718,2525695103493445145635467238263,217629079942488143663766392,33832128924828120125821589575048057,277153205770623905612335743204943076219,24988770503469386293974805406063485,28272909951364731802407303595560216455043691603711404557427487934338341758,3060313513663706087304756206463,2535573241531037015198573435776,19797899940475415060339222150617989,51427902914614249668484303900333891141202288905716219864456071,6277802215958667201816519481664925683603385943346736569225,36601078573765005843339,2476177510334736138526879456140,17039674998013049738214102396634022754804243341,24339961177119318538453712347700110,3723878398533818590357076351888,3723878398533872664346716019602,33797822254624552360852,276871759909884328860097429,308303831273907885884480409,766339488225196793230414148793732721784258083863960474,51428197111838575027990076985148101530777095850739567753993123,20284826335851861729320266833140654,3451287879114850206229613951522507095129646161331991965953000257395649,824323408459826025748362224791414519107049591039491544298214765100070906627536119566849198783180560964607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1231072701230469858880090375396387819177340606954289568996130496398845951093115224773495230730618682315377794037699876646908912052851369222678079177679399254283076519663542407663979874534121459965256741593262388142521474120879725593229587969897024637398736687902397945459267829474517762810506408317919250843607010808551971228983577295840509268563639422530450380820064478132958618879227146004522283210220296173137119866121926924293096393491838814089620002288703486947336254405147808306252812825848027593544156290813139551114522344600965991202249658801484597062767683259524036118305791093678629550616290833518523728709964423579822346920100010250589957196750105782703648165383543901512485517824251195651038163894083698949141215845547317776520354524439777969568347553316789096420512425019666387673988554784856028664061476365821765610515119939112148509342623206874313320573621498138254312533876756182397267229086454847604593794740373539061157277294486998366612742143352859490195563724009191589124422668144775621065740808380459998926168374991377656183169147571680985652974795988548127550344734505487070391929050832191197499431489526974754896089672273928377648431166086839402878824589947685293018893377456109350137790388807548998529388883895463710436772557114789928702517824301909201159232314665957759653683691716637176484086660687598992708246909886654657412412153288036047431250721027904811990553166507109893020921735253801377955065150719814045033755362276921756495907654172667593263483873018242950783867326819200877010768886258165846211798565463992071103400455565748615747935811500705602375818421911000762800604878889044965191726348396469317381233614574905027868493167825909757063880084099863009155892203040192111470723024776038992908736930853099974795148871501002827365938473249496486676898846631836828213221089173495193777817056845823529477047342944997564476734350854520909240911947984046191409061970540314551166205791827301858202461523158682962506227820385558499026269655492332937119644028989685983534310830460262503757331411425473695464854180922359124245103190747174134527105000664751711912778569324029376769281592007966005007968706503630086039074751579789581604257492514236420303165403010003435796262458879365536134226846090158985332286006464604513961600257105396647748233255620885872547603948771970186049299773013190663908083493914946683631662290978904148932878549380772406677460451318903682614312054893134112089385897344130656764475316827340891071432718093325072243099452257393262259890974908532260041527696360315217606808571990239393424544491156607758515286222215432561576246853796128342871348553141146742452669704365767577166419194190834495551456794023937543887761526419265846990748886023602163655364682161888348303462063003039576788274237967995396405657893697938191771090068287393433207076070530505979892584223682357955853969799838525527301183988722140638525331478387663161275097294173745745834172912966664972358604311539549922917368423783326046571556986298851754685511135184204306061803140038469262027597603956046565271807338510092801495575837560058703518718463081624556133797216076479240577806539535615765481823492294653983171952466560872206449060029262901242143919664046189154403077425281418854245916518524495947670271751978959734455193437688664204296595026555095093369855730596792862369826193524285779932949425473475268665000367382449445285166630741483115973975621170680956128386450463582363941054848818322638700915122257858601777675351816980455628795823869742821536666048868390271163616331604321813410149042707471172272908202365338081114693568621891934505071989339222101776218775210427877273726124923033322304464026)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3451287890364691567300151281527467792776981419063223332114962217475088,37634654943364911504401,6277760299724861265779082034903182839613527717267534814228,362693684952237913229597718,247857539806734889492552728,308303831273912283930991641,27585225980556892053241351174396954,3882326258719940343936451812380,35422018535405181606942,30698553024673011178529,3050406367162404153155515980834,2297888753102746234897924627491,15543070626835366956464786348257299433285788945280523867011998564948443809107275979817,308303831273912289031691307,6277820180004748989609487384539483086642479912047900662925,11062509097488693951017125307846814380531064022,33945143977044304174347,6277865080988801888274391897276454684037056366561931337032,3060255484043646857000322866523,37634745028553745440094,3060255481682175350000681491807,766340951867727441928693898014762439365819485369179536,3451269787002174350083193549575669787547881179051064135061082983407071,93547479214701431168619671931057142960614765010414,307104351286022946471058928,2505892904176652344478271348209,421300193038776753902367905311934475334618968879125778388529487347,307103759657210868664344054,307098446184188333862723064,93547300874076715909615578394091888532198033497593,4594082886394813946,3927605124642086395,6277799224630012588829383403287845109958015955328252026365,421291755240790693113760842699937736696415013805887990296946712063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2886010805943676426199306932900237693589179318833407462491964990604799027109570457817130209950465615138815073095682014116495035964822824756770934189822896237557731595049642970440362758752965834686046681461831291397189555694542828663549171778421454143044091213993131973818695450333262497406527881347105979077101612680023533108061690934348978297732124864167926681522874976368456847775580192287445687920284774751541812958321623767187343912969311368783345604690765604051159301666441045312460271324021186955206914200583423260175887895396015973328931517106103139733908749463226684300955040493314309016619787781114590884416322346814006420959230807539929064609263986556263917324773490713896028245282286126757050409094331711450790766099987067324124036640967517276067482559957003446751988063720388579717210046589665243502175944429584808051734571118626707494455879812130847534071222443920108498450493820001708248782708231656003933062624241019896424202044804667928382823007812950920511401421886950233495903932764376883595617871106952760330023713882727827990604677053432040475539967361151416564598313176214262133969675703471321413272611867021827049816623470942881615577362440492173563244500340163158200870595668229439315559222694589886037195041388728459759682655097782963296317623174628746985153312208558788038677263387913646244227379741053977697646090194817266507559488635159689050595406085350953242827565066948566640274996194202209458063274761351823393526812195259445806297790209633552296534790899188672086053864647098836425784903646974205051548141267199833214554617709294108763536297164130713732859001796073280922206712551837876986755641255739616488594188433127616909872757464903095518246847073831849938902135147266245184457068498224092197223275934361245927901882870725833134491684007135205228146867831577786236448762526877036774182174644467342514112608527876301833149609319382480424031741199908584801512926037049140310782005887678002072119985691034691887752039897198067716087676701027866258002509598391216693680777946105326901052557307521459711192619861836082137742260961280864993607753488954261476666502408904870276774923255761915786128612009235743887471450782140700095044851595965788243637699571224573447490451276432853456810523229872386942721471455997422368780468584788491824475748951970649113643386958514503053476575695726023855954992399754432837280497407593767574915951598402873024036544593848141901896099357003906474878908884736567238220368519111435906567477964804153525577627566811349562540442357616125934152106969292175030136145465601079478720263515764720818248818005933024673479570212138189291481308921009526148444143214344963612964730116465511368251519502684913079223082858865975956173427016495973952642385968505321011227685161955087166786074727004766559413314586296960333578878436478373967416771428280808294924259989724457038195769322099779923738405842527903246715556368454225402963138504450477339076857186431382703915584820718732200)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [51426725805370768604212756763883815148504320157350640296959488,37783417958408547638785,37340443892473248226818,31436639006588096060933,309522349994931395518701062,6277823171700250882891188635170168993223104112236298542601,51426725805370768604109307600377315510384621139990882857295370,37634745028553745964555,442483380261466868974722572,276876482798848542256012814,302264220284781502705278479,264782501767774642820324880,297430878387744801109089809,272041074776381591135362578,6277859089197464240905152991788902113986530722905463234070,372357417537512892522470935,309522350535479910310223384,257532193801309606060924442,309522645611327484350406171,309522645521233511772429852,279289021235282238562311710,264782796915679820830973471,454574999820965605759786528,2436495720228649453464509324834,2931588307957733810748174933539,3525793483957514632296224038436,6277847120231990814283896785256134186399229636253224050213,2535609513437822187798076268070,2535602257226753569969767325223,421298182992967729074907622940369273923775454054462417488873561640,1049896472307865294177635114537,2268167311384726566704895467050,3050387024349236258299932614188,766328161587507478732798090057827499288126057574866477,421297581421163861094139837594686253362778464239451578691612876334,9817805478959668766838805465538095,10304553583165017636569135665094192,20528274684314353165447461222391345,10385792185696870026159227760057907,421300394028634924892493926747893482172323208037674995592327372348,20608176124192823071773857920720445,5274040587752291319977939710025278,20284846158609854566378692655390271,24015492190628864643006710911540800,10385792185695836269885367168310850,84415876746671973370733302711711669827,85080409535713575534448336886492700228,249923746626636680276808676727407648325,166172891338591740477356867314714222150,236630168396478300087043061359214992967,67131287827721168169719828957738573384,213351479175056795790732156204454551113,309522350517454505678577226,37045548195469024042572,305886274800611405442391630,51428221688637180683240333044238888333224165215237537745116753,5709453598047630196519314090189965456724237906,3723878398533908723924691361363,51428221667698613349473329514919469422455278384900401295302229,29856974723800044516414816594992726,6277859073851607845949878309307103981011731964180460510807,2228535088418015971499210841689,4090308651047897095822405213786,3169350170737839209475057131099,309522350283243140362935900,2535602256193645803446979042909,421299992220591000889439357630740601745537788434673973078346997342,6277859094678095391785739615059013895898881172549737422433,2535607095586705494857716997730,696978714916070380360382073191302124805732,84415146312492507355898273542662561383,37488107697126567353963,307104351141907758395203181,37488252056408372059758,461847149182795861154799216,84415795537755828520043403888373800563,2535592584787124932802786139764,249914336579042632531460572692985716341,139587679539010991618061380283449617961382667722358,421299992196062092769436166402171770442282935155186009046173130359,309521759915322405422931576,430393531643407235837730426,19797890041790804217986280237178493,1267796893830737750308275658366,2476181137111960740250951163519,2476177510334213606610425716353,34536502762275232358018,379621450422038109479050885,51427755732170718179223045545836236669244616981014413059595912,421299991705600672929872469203464223958677350802125712616144019082,2535607095586795531661597351563,6277799219879017208465285966353828514668781485864758058636,253901135869125508853243535,170161468286807502920182803815323836049,37783489987422799666836,36601583168240442187415,2535609513438380704520614157976,6277859089198757705905404189407427213219883589219697073818,2535573241530982873046192791195,309522645611292308568743580,309522350535486500937539230,227304768017760847317999263,2505885649293406934004113481376,24502408684908899866776931010027170,3733781917667456036819493723811,309522350283243135798517412,3451282951440391968691902769375218294607817042762166325789852454657701,295005647258153567937765030,421292157171473160809925784948262266115913701819225160970870759081,631635859755516942799583328910709858901674,37634727007558166060715,25962752096817538851017276697386668,309522645737434879845342893,1197934844983480790348695737090046016691889,4107678716832423603,696978715322273227605948756215245447372469,16771401888260292465008200579203912894803910332,32322569069099636367037,2047307549851606683903408744211858228289215,36601582976923270946497,23319278795876943830723,37488252021223999971016,20528135976995314944658188500901580,3179155757435102593695609921230,5709649626614249296138148410325377285687844560,421287737797597336405398692977621723459311123403043988544075112146,6277676489913423901874793894674863864848519227353479814867,253902021745186611139288788,307100807313368986607197909,37486918810581583503064,270825949751560991858007770,23319422911065019686620,163512407106055497606972960848680132317,20771713137710893137283378075049695,26566049797667009371872,291385954105731089848114915,421299188653489156778795491287454386116226124066294564766000389862,309521760077484977357627111,2535609513438380717723344641768,2535592584787088904016773521129,421299188604413393665440778995787370642860042648770160922956439275,421296175129582023901174741254936315230736628854797828968315920108,227305653569578170133159661,3496097430124663032834954895086,3793203037191682791815397777135,51428270743478168642212530748619977520969316858374877961559800,3050356800613450073411470663418,3050424501049698372592063323900,2505817944576991548189960871677,2436547711122496689609221283582,301050276284162521898819327,25962752021863695240961919449341696,2416716485631804297076852039425,51428270716539039712121552409429423600904290340642622740406020,279811905220486822755186775288039218955,2525699947904541684425098731276,15543174385595347626164172592314260494268526597671746082252557008698350917267576102672,51428221658716223662016734620782174477576315456517144150646545,309521760077504764539870995,2079960525695456534581293457173,309521760167611957567561495,28272909954656745155229703635880550143747279603202516516792344016812547864,309522645521213707139391257,3723878398533368230394339827482,309522350535468914121023260,2505892906980809632061210926898,305895130102515090966093619,15416483468659673580700263795695412,1257883702847082989287178084200,279812878904908069673603906664735580009,309522350535444721643167605,2535607095438789152135241965431,51427902773919140573696912704618222539931688413582906857201574,51428221703620862405640025120876562907284278686676854784761800,51426725805370768604082065735432403765064805879115141362327502,421287737797597336404640282504662332773049304368465000227309723628,309522350535468915193946093,28272963866312713267046031161610949002822032647087621096307846705949548543]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4210622061176190708113997824110364157835612845879623624654267715348814856355010192992805381564777691000455539219175594403215339123647461805741355574963975893455767540140773768466970588255405604802003941005253815274094360376587779996343808527773969167918397624728745831751213620654648320826073707403323318357831002178985736842401217269480055256250345677835537960144434063981156766855572423867245738489502989059009610266989449919235858074847740238980459059908457326931292814729705006806010584464492522373304006045189277940547686412092119651166475573065071082758599468336344086448787141364261808897759071924114895975585550754041983396324636103030688911558917824169641014231567973928388973239283905725086966871355924167754247746309948600448136793871369414429202146050046463502905629861460734459025998089657222635024967733795515284427717156613108585619113163245375789700242770463017556946415323367537961178894891796919198296032178530785298684979774809113507026415502043162969255595285895250692991539980750854820401067505698905026823250379553684031089668982480608058996043674314809413292601418824956706429564697768164164075606936760361644970963541679199281920501341723186193845569732534477896467691392840290823196732152574171131305990897902781872672523918870878568830008660681645224036978821491165236564254907060914826354392662806833948553682884263236120053232759845588157813730618700169168862302798854688401998422673998381524331942465511813327685315842791261147722314520604544099078377376416041200690658827897842169368372276509677329156130828739249371485204776498277273972073529133833351221364006498825283780935376536477310645886069453329088156552704584084861309194587068123425153606345598977688624500724719529655987381780566147431662833979317330491452131938853278041216799345581219255384358380295071345564084956194034689820526077275616075984331505017808920833622304967501258458504841937501418735602227618781348641849559877401833262212104657225880908185963161407630725845061696922558837431604387262425506276849192414062835077738927618350397727917079415603474350729791854226184939427178267541594409768935479966998565100811250831763667374150181464427813377854001934810541857061743621254266890160652347780080408570016052912202402883560867946496691166207663048947561075926295807210108095940326803774127680634615018682238028831194866634753501941985535858661455481343214915393126636899422346483257454410380726892920474722757646769744248214441014199557569554916141925695897387184976347207237870285415404479241582160978890297218369369212015722324307220880486922678750969970011363110265571068176103698624788824694270716081000046626503994423076892873501162712964778563799511345131118872072832436816149313952320764003208770481772008484626856071305766616213187238683565226339389094097078516229403880721721269302491920103213592683068308042114763963105682348121287596339000488182339279107507632186090913621273804169805679080273207035860947579963502589397567458836325931023608866431023010903616722323069030294809781866987925433784176691174611027490228089291969280744640868507151690520500934460378019556508188478042880020541546163739144839453124311450407774180047431966675753520966160370574641517521098668644138239698711743580932519143143151270582523510329971332172466868892315466844017630456726665894436055128325502810354377197049458242935869917760992106140696629790457369985473187578246371983198460920094455558330855817207448300816525933011485344225597817376097047871968795184073522014282081898982837975476247694394008372749337423216823507881056)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [71783180105351550847581817539557466137,51428123599943099117383902609892845509212229296937468091998378,2535602259293131190792571592876,257528946850100063522169006,309522350427345129734840496,162184639830051325739460424228714717361,6277865080988801888274391978495239288877268722873122726085,6277859095045790089508148270886677187125557492472702345420,2387020430027470696815352225997,15543174386499421129754079832717145748825047835569359542584357563125447902301741424847,461828554846766162560098524,17039707665120274088873382851348301961787220192,1747775317402283200554601264791981019767012,309521759915375181712629990,296220033944594930396471527,2535607095586795531653274837224,36601078573765005451498,29856974723800339592247008747102444,3723878398533872686337485447419,309522645737417289002295548,3783299521305122741461758976255,295010370147117773816504580,2535602256193555731454431830280,51428221703620860933769063281433721561786455703186370710511886,28272411106775509876637104150570534266904385642046240822567422740700209425,3723878398533530359980925165844,2436534410725430152168987402517,84415795567535306647334745246839349528,421299991975361793393340677031480545197381642147183939739742150937,28272141500726619175541252225044033855295745090729944073282071863037665564,78947109100712810709900753272474479701737721309141221412839709,81357516167101296123213696410986223605521025799815410665791775,81357516167101296123213696410986629704261034280157810429042976,82160985189230791260984677457156804906782127296706807083442465,79750578122842305847671734318645061002998822806032617830490402,370025925398298037625641021339275397572486257754318365497090065972769002299683,28272141500726619175541252225222461594955797534477549902164917544271618340,15542774161088664268236308660363700307685018182992665094846886203348055756448943186214,28272141500726619175541252225222526937146425754539421535767982806212485417,28272141500726619175541252225044028414101431192356127288433579649967202602,295009779797226828402893100,20284598508946780599894638062117165,56377825827973983314224,24015492194255641885658020816920881,308312980876996044913451319,28558900526089675608296524681814329,231605383173952464286033938234503571803649223239608889774347693582841781887290,696978715322273227601225777172449145659707,84415795567515961177601501204367515966,2139382853850607218198875578687,5709649635920062369688077963029934654043496769,1257883702847407272653900194114,85080896283817785163665322033730822467,2466273990020326920764349260100,19960198792695831695346800077250885,2466271563903627561578576093510,643803781651498107510304055623,31732093114755835896136,2416724952245188803124070228297,2379064286674597871246128349956718882464824275286711270292445815516030352675250516,162184315222353895374032518914072781142,1682441102953482770619957652218176937107806,28272977346294886129639818962172197441408039367683510346726895951153504607,29856974723800339790458168908751200,51427510547860553583615250568265166503825164406556583882170721,302264663042668083249226082,257528946742000473761554787,29856974723800044570495393638949220,28272141500726619175541252224241092671338579966039285820854109744843071846,1881890116753464543982989549929,2228560484125450226187356774764,304685907207258908718571885,421295371660634732790788642916456199377224583539330505898598900078,696967412583883564673603673563082477543791,7449145875023738987270514513097341836148744565,28272141504017829255596747224592736408117381916755644402206629771588444538,304675872592813961407406460,304675872592813963555414398,304675872088281060769833343,304671740017608549830271360,6277865077700423204279860412536936326007435782355527442822,1604554069186609381551642026375,421296175129582023901174741254936234101098214248116133179310776712,2416744297419774144190507032969,3525934928721131401684867752330,3525793483219698919139366248844,36749301304219057398157,231605383200914057261848553263863696655299586828723039706265316239785613107598,307103759260823717947416976,307089591692866605198647697,301050276284162521898295698,297422908529473087269970323,304685907117057158765912468,51426725805370768604125644477951985567545566179737517029630357,309521760167611957566513559,51428123599955156684303291323783384067240353168673275917935002,28272909946428218032262194071684119207680741980949724910019747997518438817,297423794045285768494817700,16771543448384361954536723694623727460388479397,15173064852528383440886769256276395,28272141500726619175541252225891565623996851496371345365228771832953446832,297423793973223808626893233,1350403942564537838235371818403174439133620,15542774161088664268236309463906339103691012199220507990354329201448009703955095560639,1897311298961018587431190120105754284181693563942397903849279072392083830288359886,2436554964677522463775326413263,37783526016212301488593,766338757474389017479635290963315416857338022771073490,421298786796354517039134677410878348346262872918011684969235390931,139589017583722903455449925625923516366415752798676,2535592584787088897419703755221,170161630585714127508502509839815057880,35126762546024131371482,309522350517430324744298971,305885979562621032960139740,33208012896797813875166,34831578539479455080927,309522645052762382226629088,272037974534283957713117665,309522350517419321306489314,372358007833314454061359587,305890112173789270858408420,51428123608937181843925876342259200517927251119624968448811493,51427265279720844825430393670442171156727746623830901071847910,2535609513881066546688106078695,301054999191141112865399272,454574852247034997724979689,766339855741499443751505235316181384489859674744857066,425564321925098646422987243,1257880076069948437562737533420,3367308141019678125708656026093,6277865077702519496107258631449042581471490388166796681710,6277865082452489020413487238093662776470923533857787781615,3169280050826692272139925955056,3179184781248035068031240806897,10304672454427731124352693495112178,10385792179652536075982462998847987,10304583290099183026836451752190452,32209664899880449968965264942965241,20203696703488673520364641367892474,9817716331555491848114816317956603,85080409446521439331226377345578443260,85080409535653122159773757137777598973,231609800857832532841120998072551862531513692254497021758037740671071562277375]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 60634166843310953927475010535032166255622951266043381129605527421575478274725978254742195821097819057978110192427652889010174196805245761623569561917380558246026674651377352454921496150900468891325342292740705380852924808918277573940773465571444701688718885762424020445520984291787129268367103217247760364386546611366648762311659580627959240155237533931001280848981122827684347736677577079281887296237565538371840715410828019287028073242293232433630391824560340598835024847980138313291760689566784293459737301211281639005534933346935558005329483843056021433915402309821538661316945762452558946741282696730608563343344172168623309593510061411228602504847708598416155965870222762082030383745863399047564164337964872252889325700261414361412426181805157018389447413047652857637449501357299951229298430984898397224395412086841515050955544080272657204881481909262188067704986408871146144007225565312484433539989676494712305222203533148008436084331834232314885230981538127735931786383386050437670373061532462979449642547889724120675756994056452749516621638810357941445219566921827318827769078341736429770761222965777889265951766506271169407035639190403639691103577376590131789349572059163833795852807472765411992306035606354836340802123317942098979209096707326033618491013872366148175376641951927964493253262742500161652235585367055778319828377486900373555746503635000106493751534449531243223751948877463414136764844148635616718901402341173465883318298846734087219668957061970824912961305364734532615556419538564350328283375397181186286561691596475145778342997739689737476634165889156902656076880920420290377915481715109669007369936979516190190458297460291110068393988634088096257310682631225289607823226447796059590611637352245339836042596438606558106561371234375794649841463271594785540512602354675207349393165548616477953311331072574979640953471650241682034064922203539702692034847103954540994949213766772414414733277962149758402124046626680480027225499972436170667154617352235687453536098845368580599375235172848686180460078881083160196834462957190423299559222609810599100285778624215208517603613729424874629865883925617471619185509426863939363829404681570758335336457397389141455787870113363146974285454278338591048487729317639401815272646197973278058496126549699315836371168237162980604726220456411937756446869318761999359901617029323601551440701014304095778342391950233006795737344896590787785299889732730435983480137963250667961459898202189758850952717100258051407420339915748811687010922486323266026290721263709583139546033450457986963782131152139339233674782193141410518910348841277898843611944008934443843641577487806830101784712926172382839908602999225183377113319438359600476544351419304767171284852950865186605647938176163941020132660418241735814203641359886033393049889802507427803030489454024442392422923286356197563037492730777853599670689556825088158348540611772278954068852601936041527814285311356972428228816750639773228906533003781811411790460455668174785665100687656010725267436022215626970777336148952920046133618613213541179605191106791865105812505461134219730024313782473506349673761026015798050104256237807822384037122471060133436930967500746918220786276995924072503935291227382076650624317526781239383471700005393519039960276155532657786283192673672150243933156883140475675825924397577080194232843275325975532452382530700926113968116454828136472816136502662551362324754445250126175894784942140417141986710800572928496454046753999886284605513438931768472630612115506678682393149360)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [658855790409771905004532527396740156858881,1897360154491619514160400533603166433877808623162355237360205526769753546412040706,153551436710386915750322725,6277847119135150962439366616662870433687259185401981870630,51428123584991573820767765223361396229929515186322596370358824,1257893376614931234149139489322,51428197180698686350884307645670589663162310152955518132199980,28272141500726619175541252225891522062535918858686958286027161404142985774,231605383173952464286033950208221958632608015415122564217962140754304504635952,3451282952444850834016381112266127832968840573846401786281412183499315,421299188604440332062594206140506951970316662724374767911992336951,29856974740725743986920746115441209,309522645611318701143827004,2476177510334555939558418129469,308312391463996776758846014,270825948634668285612565055,19797979183146072394007623774642752,149555918778703749344625641970375336518,290164629966060217620406856,51427902824808628031622877555740774136156284674430672091521609,29856974740725743986942751649833546,51427755690266543322879825047415593960501894019901773195813452,309522350535431527503635021,309522350427358332196889167,170161630585714125146778825438753399376,696978713942792017952130642326770531476049,25962128096456822802554303682224722,85080409486188720408187519901994623575,696982703249649508479343382827343434719834,80427868191265308566957683848541905501,3451291182378142613098687497116842593226411338316099775634177288086113,15543100273229708497855277387884334691997845934711774255084579086571135319518766998125,3723878398533872721526152503919,295011107998866309462499952,6277811192866340872218218777061277220771493380707195331185,276871759909884330202276466,295005647204103772118819443,307103759260823715799409269,166173459780896683451999504693614682742,309521760131525973862294136,2416686262338794028548527792761,2416686262338794028548527596155,151546921076557315087465407751392010877,15416493386689754300513593473180288,20284846164660239679188154043835045,299849023030805142542394022,301050276302181319259103916,165507384894864844945265952432606913201,290164629966060217620013746,93544669299027679888409646164253910061912425800373,2416730996874286876269943759542,19797929666752245684287226529292985,295005647258153567938290362,22432411854889262752444,5709682303027043301730011855023843929941484223,309522645683363088960824001,309522350157131355680285378,309522350517465499452089027,36599511303498198393540,28041933645486076699334,308304126439840662987023047,2297888753102746234881818403528,309522350535479910310224585,3451291182378338793485852434636725867544175042043213110262011622892235,4558181610442859213,290168910637725959495099087,305885979634685230510121680,304684726615638193454752465,304675872088281061843706578,6277865082452845832336663728063916467630909375979311112925,301058836564314606005330654,17039446328262478748656704012184616183400800992,183030493772962572977448903627493975472123388230434791036762814543178392245135605315609314,307103759657147082225427172,3723878398533872699523302990565,309522350373271147880817383,302259497341767516307956456,11374741344233143026665970424520516869722546923,766340218976026348382553494648148133140357678703616751,20528274684314352480884928457843441,29856974723799011120373950611497714,766339488225196793230414168615282231073149108463379203,1350403942564537838235371818387785034736388,168167626293144642125350187736642233093,30506011848043778176238358417941254,276877220794718876200477452,297423793991242609478181645,766340949726834124133413739644778351879751017883280144,3723878398533818643129607955217,425574947808184233476793106,2535609513880724191750686417683,6277865060162225144900260578912854975729812561985822565140,51428270698572435244232203910698390523850082325375495968170773,51428270572848948387022922033327705551323045619468649192792857,2476164204180808097878546817823,309522645521136743473455904,3723878398533656460770491015969,308310325320554328553399075,355440572648317116497339172,51428270635708134031659747737387761281893463871118741849023429,127330231031341397572441331678028586860811517866728007714042204399217470252587277830366172,51428270572849679182464869911928959116690310146096783003263968,3451292827882332072509889875368897522520669162478609664872876397077487,8544987157869528653132024619090858264789036134145420223234977301715670110046342864345736072700927]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 18257709357542733722257331150871299804346140991600704643995936798975445190498691651673856036244419412596719389711304626441146958482484072916388135537907199517948784634704445694964733144713045357734655341163898683608920677046668272788689359456160011678844558194998883072131349380020888369570451839218683910574763175856826609093835041968645320159527723797554009044641413409234620151636079934246421041212088749331207881402399020432065460889470404248719495839458248797851636289789708074198388630925740676861890170980813423837125054337359031447846223056971477607930036470264436518655065405443043402322835950591891142880970640246674924184095516219858053356124927120928351652400351321930153891235670014502217527002086856530555711312688408627454954667867346335080480181766631521422578028232364898360894750849925151074784913035586829263126816953817209336640793766327779171516943539189341315438716497806039141228332178435877571045226916217447649812521621776702497514671838541243735494864832863029417968727795122810503849700564544824535749010686110978145936266326695260565632214213465121691641466612740273191440175542755731458720540855267938873547577193399311743972262249572472933627293013004967148700492308976482198094325755709171921336372577669768476357117938987692199380373938489034373760707509604886413191655850484990992810566232975409052629904281645674630218760338398026536372032288162131089448117209248583503779445740131254864583423763322523265351486498461305766439460494674390781710509464418597693697036332235684764493678917874899657290286288921458406415079280303043047637083410977467102341753519421643552489603421875566660918831495350773742584831015621790191749449280346242256189893780551991739970984858099827149733798147048868303773260031272474438157663991874072114603844021408232922682178018490165476548271906897060926049220438632665424552565586996522668727897862722160740257199190671647511189568213896039856011949643985629618169249033731688864937496131332089331442408826923139411236532399819418827707973259588287544939042617830353282955233033189087321778927528132768396000880880947326585113909707856131771823884551263000886360360484831876488224895012400624607239101157870691654674808040091964897588637683296150805168198827990123541552519445834984549734082428972124733758544426084338321799804821351783307190544837385629472437962807985388763199800515821954201788324032669418059010266482183677797250194015914108303795219429592646859709079209504989322524564435577488850200263176124364891119182502942560484798377214993889085746060072527572874162676535497111479434285667618714311725409587185482811034342178072553228187109957862040494246101989333595397723813013872887521642192141949421137605877881342073885936609272515249536001166810945353042341061052023315658367968281296110596001739144701899127704401901761347748895239711570487333127127664528534463042811044775456209202861272298114838416353744844364065288985749962928726669818352666354564822713422712965248672906801179709833606960874564703775724167603882768716688152806309721830755149932340102857530023955028047552727792315683824595461986603467135333435508400418286782330686471736012480389996648655042731711754740366987224610841709156618564612560038189360836396656280861664901784008659004702377929374378)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1065671462589152694146249770620076824240786870096929841,766340949726834124133332590199323116631970830492148796,30507200271689974968737587741828157,6277865060162225144900259037271456896252191313533846463552,85080409535653122159773757138315387969,19489294636438305761248283442943529786541048343377967759498027514326202211239540761671,256315592190391944733566032,32026880723170248696946,231611788776489606768712860150683487157349380505643204174408218945318592750709,163512407106055497607063043837954630798,10973240797101630572086985925557503430237103250,6277865078067448890536013748527218674638448601988894860467,299844891680778949317239988,766340951912530382145509490787011489017152322307138742,2476177509301538271429877998776,51427755732178391464259672274322444833973174217088830505526457,309522645521136743473456314,696978713942564241822819398456502809273531,19797890041791246993900453969011907,19472975300166533287449279930705094,696982703249649497591336151901919766652105,6277811198712971842407389307323962624425601767209824462026,6277865060162314353328231271600163070871325484700885361870,279289906697023172663289040,18256278320419099347183525222589650,15416493386690197022371360354739416,3723878399419406447471489754329,2535607095438789152135241966810,301050276356220110299243740,2505885652245102110209297261789,2179022326682076018710340478174,2228539928253491229706305447135,227305653713693358209017058,301050276248127125394171107,227305653569562776970372324,25962752060549764190501019967268069,309522645665370679878853862,37783526022810445784296,212686865177167964631468862990935958762,253901431413351854534927596,10973268019690984247164062995526097971694019821,2505867516734332337680407635182,766338757474378127778955284652731229093607279798035695,37783417923224175551729,10304662507381364878620179015967988,84415795567535306352132763886609212662,305885979634683025581581559,22828642208920745734100331122466788617309842578629651577074509047866434300654871848189,46773717442720456406283881599269435939670615860495,6277859073851607845949878228157629510966517622534170780944,1377625205448634740013510307810306161190162,6277859073851518637522572392936392340125126473273285322003,1355848463355920025909220346250006740280597,4169449759243347583309938173206,305892915628477941418534167,658865096222845454934085231954108244075801,1897311298961018587431190120114734847438243644358635167563644385305653177227617576,20771713137714434804059139252069674,766340952447748266910244446183868727560712998450668857,308310915688428879440487738,766340220626292382109561077145368558386086471680697664,3451287879114850206229613951522494465273057221670519414922016727377218,14318407026049481629844376046253218470037202244,51428270716521866889460616499502572479136732779580286087505229,304684728399063645894780239,421300394028643904358553698705123605618219404700279970543000921429,3451282953047378942051952699302264739632340908209281437734125335520599,6277820162831926339562613361655372805349889680660214621568,34156647478486546852604745595626881,307104351141907758397040003,69124724113781719544478046789516404100,196746190303224765349458874074523280774,51426725805370768604109307600377246183323387864952019146220937,231612120114242374978908805457834584643595924985564380624302340356856994833849,766317930897634753645689235280941668992500959142979012,6277859073851518637521905669003335156012241076460215051767,17857619324609293952504,421299991877276095390220557379999209811781097798287573598454654463]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 3893535133739950687844060570776394386650060232800395451157910378538302308776988975836110736295061502306757826901968821889933613332517590955925499105308872323564872620402167991904472251657602221065447156585577916825558778868494541662269352635116093224382363136027041270841356264034640234433442900746292117603501456712831031564967873983058967288394544751916220474313545922140890549622753879842706774927305784686593191475390113356559486731745580962729484458694383206715666875881811495395452538408555710880580352294664242338602326537913312960892994335366685062430849509962027856972585192030782691901865522069501730199755432475717384328571092476157866227713409698655355012577062159563733974239200385243481954806378041876035644478115859741297932766314280047180593467576272255234996527241903140397614504703028877638847040170343002523966585056395379153204299234699478080990832510835857606394866506223926085627552732824522826424333228650250230225180186307764708320522244626418293752121608781486262169293233068844349921768215488269085434571937897330920664401191498110866238730350804265663442268251767167569199436560281192491127521838615117398877289285890816339677326678118575017500417856099421532941177832221898572877911956553953876881525855654945528980176436938854222071083027008497106094576659092609912536479039852300541951851415410399433679837422764277481732166259919892379827647378219132347867183344918057453225430642351899507371397671882092149358717672626592921809643723892554541088166222061305178458420668752393894804004839827938035961103969876700683592063199298295671652862228465461112269671158816365090531460036336102592632936878835479032185848210631120963848160676355813599019714764673715380094182694775819219548428093892366094367257690031446954870590816283753762443275148219552430255874665097859547830760261592041536659838548268556084510095574099071698273774521252110836555036726254848813712882623538493070121999393183885150546165310842630229452670215207729752607854223003164704157848566607577412803845218183596381072523454714384637638455007978378061442990577453809518373334862214118780840867380495929886587424634987658844301823749731253837855986652624079328143264949934308362378694131018521728300003245895050786922058438920724820789444188348139451740386685993815450179300657192542155206465930831948765929043798336120157438650097048448157649081449642090139768883120373351689373146233180038152006462003237211797496552065186350222975857975535490731308571904994953613567122863438975720007508628001589104376381542206398941505248161444924955070132595377239368479418872508667951738401498545901619179533315734849086694823978644780075378047132396569271183887818910544334192147693031354774890060608963784816540463999052043041541706708706299241723731816436314464300541859377318824755017080912855302626119996982163954909458078264519145665485039034515536580666512334427796854588469086238742309443125256404607974889415974464142834289499744263681630026725447136872076827411988244789619114062553400823149364808030064951629641367059688611093134815208939143857876781484086420563585938695451716781183940656290936948628838623320202954645172338051950179797107704602088)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37634745028553745442359,25962682755250377431154673724073528,766340952269140855502245114562405368273489992476829438,301050276356226713811298047,2535592584787124932801980835585,11419027014041464830125707912642342916112754438,305894244748919932557600521,6277859087372059065203363786637936528238485313341135038222,51428221679674157765762748026680462941727925844782899656959759,3644650234838800515656091739922,24989077562166415892116873770608532,47375814720003722127253,85080409535713575534448354480558090138,51428221679673061639534749849491810178103388632518157707552667,309522350517454505678579612,290170534095339431124182941,275659882268902548737271710,217631442927400348351375263,34535439787401395218336,275661653156333624854226849,232139881090491989481662370,30107680711777067640739,3451189148037917379826813015752445538976531383145745126133065412913060,166172485690399667443894345171471869861,166172891338591740477356867312026036134,81960117933698417476541932195614526061289899920141450233554855,78746241845180436925458008010932200856245493932575864562952104,79750578122842305847671734318645427482821870803690110085015465,78143640078583315572129772226304264880299667809907317249714090,81357516167101296123213696410986590085344073797472902920316843,9637098278895606776110931795956357385466030433244777949100,9931337422741857436915734425169216748720828344704029566893,10029417137357274323850668634906836536472427648523780106158,9735177993511023663045866005693977173217629737064528488367,45169180346471928421098757487704516305235138886025191100719002193941538736,3451189148037917379826813015774226268915502628720404040791615911110577,3451189148037917379826813015774234245257132050114675480440427588659122,1361294976367178526699416910607175887792057,78746241845180436925458008010932389046102236582762712017446842,151546921036939606610116493107076179899,1897351107571985900617099290513224449706768302577120841129920067251464741672232892,165507384894864844945265943636241459133,22342589571894845334161243118590573177749437039847996952729835759665331084611279955902,15416493386690197022331776322152383,3451189148037917379826813015654430257731760249760655007428480193406912,10973240797101630572086985925539460442811180993,1355848463355920025909220346241205811980226,766340952179937874708122612061305238838790596469237700,93547167004268651739895690430262645472672372533189,20608195925187789342023578628696017,2525695109101831875173613774803,231612230420829603810928077687372659733155950572044740885921833185251809011682,25962128096456822802554303413790691,51428246052920294532801184974027339997116839699150528131672060,421299992195915426695580475015205719762341820080356700141934389247]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 6621653671277141789370697858334665412912335177840097612811659474454190642355363080842139948314565756134971807420332396174127655497501292642090955704028291199256204961998835478258065536311891622137673046558832008578915114900694587195649566617886761751058091771908757701964477748496909135862969765513569790136472482054678452013414531701907230475470205055221697887309057806136616855338324546377027074838140281150621960976148830584432096647524498456075886844892966347285466738143234119406401852296470768628139737572164042378143060223109916254960283369630605037576624569086475830172732486743646522782453624622747346642027493571447188545008064762286651419270820364842860979651295340439448805361483649615165558846982221006748926420740698832594383705802465851586282653034144048467752153010545872625267359651603907569991771483350370250927699954152577090122898693897995234762840474397418296025384321851544031444241532574991228198716837979249876708054041887793303096919817234407561724188236662806972206718519542416827716222976665798348961500535256082294140106144192273261531552234193289781938220381416713602139378307676075366537051515519773984301445231309767208427175855929238142063180034943807574479833545538723077899680219073943738747744055871839366269765469645248903052132142196436513466227744932113415787207908053008608733740614188452686297415014570256095480283886915349332485491044162217316577164605370520616985171634205950142017974319234665486470968463552815130855990083002140562357802451391493654629639261056750839833683701384772927893433184848125879325639960853000089298227207967667916640975372101221802068841339470622360862411671679941372814658291272132051545662037333465225407330476106331821756041701896376624435634545111080337431523100993464426330058525865345123161102489783261200658944788987670251131098232072550568449302457941361274082073321128227370328562687098760843761498432342337526192655943822444891094439741209811443376452950921980531698453145502306724179589442137473044393667899000553448680079844334289184477268095649797259009614524101770630109796393765954087198551816836623061968899942603234454968978464983535878824138984218474331940149050761708514570520403960331729216867985454559221163614381449912270913205881097404108460461777332800898068238920272000856209834358563834437419255956537205562858452017827611278937408186253765293181255772711100392009946063073027003186797012390456223308948518856365468063784702014638581594772292986512059529641509211960083184756298835327824954259874153117555238120585503613428711647901866877513541049037099929411607339735107675394261872025710431495001386849240392096008247031062394544677566364805311505834851181448456430028305656491541390595252370191978932108807733360955153293141658019680500543602048743285602783820068416262460880600739259391065849755802876525300643543445570453493216452154273397402117107572267113912688055836297474606993219602048729215079810005845179161075911498354732241706528963892843527176021056358053542027628158309161139252548355411475897056952944898913752287631287530648569554128288349580699179104734740)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [36602159508052907960493,20608790240389321066156776365107391,2466273990020272877568820816064,295009336624980509334481091,421300192940670099061359448847282130864063874130556086027170392264,421287737797597336404640260711968449522666528788671660208009914569,10004897208703420102116935082472476325840944134555803363530,9612578350241752554377198243521997174834546919276801206475,9735177993511023663045866005694021909524046049051489380556,9539018564280189889175997586218782334020847441411988302029,9931337422741857436915734425169261485027244656690990459086,9833257708126440549980800215431641697275645352871239919824,9931337422741857436915734425169266321320890983160432863441,421287737797597336404640260714627230072404100218338226281363155154,231605383173952464286033938234503571803640582202752903516267912877903764924628,3451189148037917379826813015855902013237017723691534079144782665001174,421287737797597336404640260714628203766739751916044118561528260823,421287737797597336404640260711968368501975303071391855799374588121,9612578350241752554377198243522020147229276898014105217242,5351970701167199596577807135034121286130698365582934614136772836337883,421287737797597336404640260724597007839310268903116399605214783709,421287737797597336404640260724597657084402391508172638060472838367,3451189148037917379826813194278209785112729296496993837916221249988833,2727366891100444987080229872874825827361991826153319940518778779021797296090425570,290413120931957747954849652095787671007827644696374645409548517747277979330788,340173277391802455993001626766723224778620043078378009638400335795341377710310,28272141500726619175541253687660915366385037367903894673856932902744336618,421299991975370775783563373289875839161762576286752236394954139884,421299992220579041787942344242755500714008897325896778378814728431,2416734624242149630103517407473,6277856080696165383832731135294939493690191003405897410805,34535439787402737395958,249913362270612562563849539568848873719,9817686620994548998988218738977016,287758586387105632583100748,766338392098968795053225733731523050022852365814901070,93544669299027679888627526033890779522116588185935,24015492190628864552934718363150672,20608790240389321066097402197059922,3451189148037917379826813015752452186009075002543758608180469813750099,162184314865784846490311425783475120472,696970071039894946382862043457019874257281,766329989356605729039092464517559587720829864103946642,75109576449606548619027552336482544023,30586943388243852857990029369289112,28272141500726619175541253322151630760471961520248607498010241053870926233,290413120931957747954849652095787671007836951563975015429645931878792085416347,25962752060549764190501019967269276,51428270755440194168356638408306199771191061944178939023108509,85080409486188720408277585295324785137,766325238584232816926961662841223343613281491945302516,766325238584232816926961682688158966948506422125832697,28272963881133705089779879738350009537457453438045560193572527056763529727]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 2777990739104833623601450755760969708843842064767191490458086238244333692643268867941234987326660707234106578327446054176261967750349456789300382904650949408240054683902226318418977826240269414655004732665815891252184993553594081798607956818173140323363544182020192296915190758246285619666056629875102076016171884471360496405721645727410785099665913198483065400420339075291572927630415516742558117673481773864630828643930678460822214997909699174095430487246136919889721560888688731833081726935450396397584838204443201232860267045464049924811995438838433768540647574881354142250081558742270289246303488259295381271788854216555275511925261579940589187983970229670656724581435586926623332654402428742575294362782968738465816395023251723999117071173817638163862211295248847939929141533776452736117776823044049824591357100162030888371641972898636130396993904819606067701265021008094350155553476736519390962031547548774808782967704896838448011558934937363750026689961114208164630306102040309278625077794863582427912593195777439645180612710876064168722814199005477186646810825599276223544494075116921971291530600012228077136207707003169823514477560749681641481584487235668664325354374511864428989002268862457392345380598545436487031988875012286801605051105687134856031026351493670165549434570597395504663063080984642513501607002905361773192671575701535813790196279648596280079785740971250151134765480073255178726583882086860107190269603394052685263948554301061326781460758048318487622261447706597110239061933588628341219587401039744770502808269432709503521575671046102940155163757577535205072118245266632812060560242935609404749052326830948690506065954724581102969622671860406478754270909153123815180522017455568100991716003464168284077714310708955688277122069021595642539964025020326591915360432660662127912123942544472275461264498795675617118052411180790391564097604368943912353823545210926675894481432284995215133236455579057530696002028190166050730161430030237827422407514893180660643352889061996792439807877478213608107589233244752464295694092142651152942574656399356213662017202200165899856171605586623565406297275191470162608725199136872139969388643946624998522631573347600246317464111142154833028526881856484260400886286656950462399794768070238196462144814164949641284170780449939145811249426870435659415304895875971083295691530286242184094226405321771451244708636812453613080330763178905943934688202276999271328604177256374983100028413383020620732075581496584019931248167753139208899088472045799540059485303079033638642748221580202758158335836010348587717574001363898852673013347546571665851835550418744496727261149015255996335714949774696244792933884439306242803370324419791227071337660052218673957648025683849188398957253887256051294190082581041344563458127567609850402946240178289743063160503491982683471526527722933570181589232888365009576215918894280301810329254574941763158287502312079139514034425541748958128288327491231955592119065305176488951770352932771596191896244347774520920573206128288339382135756378711133565)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1257883702847407281449993218573,93545561350614357535029499858547104862636489353849,8950540276587688567566392327793068443804897944962927471226,93544669299027679888409646168534617554117287258747,85080409535653122159773765935213783676,1897311298961018587431190022017053260215423649405600921761086841291129708282522237,51428123573016759530876146604202056584023909532544445038504578,301057655846588688633408132,28272141500726619175547250594120276549174303600315231210297500993310698119,3050356800613450082207563688585,20771693325832642687241608315349648,10385554461308428641178211251432084,212686865038518680231668419382079171223,6277862089296600548839546021991715213525947426630905670298,3451189148037917379826813194278209784707081099588257150978761136319134,25962752021863400093065534578928312,3451291182376965518825732544064712244220824533216183011103418635561706,309522350427393520863947506,51428246235522136201005553720910979805667249579884304959580918,766340584351424791407602801534385159234305282767366904,2535592586705766480248910162681,51428123599955157665557858795471129135160559670506253603613439,51428123599955157888565310780777360550517742396989868663417603,2535609513290716693142194072325,6277847119133679091477527173999764120937879932170818333465,2139382857244862179753859853082,1747775317402094981678620672753489199213339,19797889998264751588655474400471836,2436561008569273250905637694238,24339961177118580614623372737948447,309520579431856258723261217,309521760167592153471822627,51428221688655085773176050429654569069483850831838203952278310,6277790239317188053101492245846681355238445256005068827431,6277790239317188053101492245846681353172409919749599046440,6277790239317188053101492245846688610269102469676881193769,6277856094581590648011346864374183635531565842675598142251,34683752310534458977069,36749301304219056384818,305885979634685230510648115,37783489987423336540980,302267762221753456221334325,287759176754973586400717622,301058836402119036642306871,284125610047548080298371896,3644649025913052998198540938042,3644649025913053013596536548155,1257893372483076767402978749244,3723878399419406489252126829373,6277865077700423204279860412536933907417926790148795968318,3486192698523052831414101715775,51428246235524696148170162184624119288658293872102786205002560,766329988464554142361445844663868394641900627490548546,10385792173607021534202577307347779,20203538195173783657722684865162052,19960010633063415109118804873718597,10304662541237634246401288803167046,421299188604416374762201257238380968989429939088768354104087194439,421298987786077979595891038038898533776936619913874031730444512072,41525058275366510741333206392422268649733891977341065629633480201853512521,168167139336991545411805400321502030666,165507384894864844945265943631678057291,10973240797101630611707111811769702385456687948,25560134924643709107871601901668922705190401870705879060360963174376322119313918831441,301058836456188620181384018,39881383658228796870613430416479365971,3050356800170584100454366063446,421292961008294219382081439987434339171718036605985162545797049178,6277676489913423901865486215421512839783827080502209063773,124962604658705710466096312006305786718,30505942512520507894598563736071007,421287737797597336405710974191791927730062855882797784622966287200,421296375187673924387063364861131066216615956561860699701957143397,421292157294072803348401451672376119903828709469724092594115619687,421293161851029823102011661002285805040099808287693640434076396393,301055737060904061247466346,6277676489913423901868811962936673140454424528153394588526,51428123453277025261692524284716841514150573741156316793318268,421299187329245390943829836654047617279858435348837280824478182307,51428270641692983058118386421156178828076915627826526995917735,3451292826475452051305158207994590266742121871536203907533328545524663,766322315580958155121125384257221419435084932055346105,70000334405872136611074228575407549553006809755868972564439244730069226955897704826612047814459173870,127329866499296935513012019402449335197205874000899412592161051250084105405474056671374335]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8164504847485392205970233812308953614681404579395350547555554779905185002911691040147795502019441010213233213674676184810418422138473471014928122406851472959362473484113905223163752327881978844497593852242969433281254216883725559617862737898910987408700489934707072525450826345642307539498366088104122458885810525884544898947110346110275478858179737886080183970025617995787620381765896179872807236622315022984702566493371261542160043264784025840253477890628812085559529005967078443000788886222697475997311438466601613770007531969997289197408804801000546306062961736209084315358603393860907305880950378397408796703172317701204083970946973514309539466770442262740100671148029305231715616543360283508643481901424240098444137961379550514187715829892054680115520775774920422548324957164543010372139435799432726909730850858085058936533960722753146092711169723604624434873083153297562115938165690149282646667142396243101035110709667918876373895448063085564628694060579636086687295143919998990370992716631260003180337994086497264402456211477842611183040431340140506540283951418120107257138259797907132863686271216822978976153002544661800390893974749460120976066299863730347462762259748068096084921466844752169871680135272312530865831865334906717383257107059275677228224788820466171518611017263147266050189952137116632371336003449913968332388827436001084287236335606967194247966530800973410769482831928551157262157798339040295010417488117003934887671736879189000407911753990633729776858756458970511545928316529682705095105413610042603779902287341400178632234822290197454854182790545220603319100459834062021179173745334769124778751221978361783370972566423172654331391019056363890624148258367013439317964369986951989794743132104793367551649136765916519626176342616174676216243036595678827609710192182493823022625510271211016532424526580102829823562235313527055396892468765859275129881421722173126563338086713050500141233776167962602108997182443746009158259840599568116391793518529922347303707206248595643751082348938211828806292227889365158108277815158012615505509480856967562246964002746455603567163835944013036082880503710632672617085347240407986444675237085615318382997435029630752433150489913777720720773500782842486871329643972237923241724033080998807194795125895609892125831747585552697948859019634833289242927065930141500695364259201617659395631890252099555231170833237137472615591045969630548752427183236654496224239336612017116652559880329060455141016123715020340435346442685052671837827909241107963053485008779348597140295183119721318927634132369774080841944903695418890988007450985889826414816506215951228282369748358066509706538438554760808649632082102999735240145100664818998340865680537870636018136407879200038458445051479025126946093371933108105760605437789068468841213513376054150666988462478752938409177224279261144914948522449069732949691831075532268347526759401936534834200719597490564187108795692911945048987715356419416453392790412173002799294646437096458493601486646538442667792660545812156602189188328896795026288620111225523965178373149832289446476683723167787770062688842848375082224465927862714657408769648517061935480348869144764252990539004465731083061908312658938869)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [40641526692552807558771732460136974097396745094338812108180753392574180401,766340949726834124133332402010672791152290978770234422,51427755738161413569053825373990863913805241048077633674587235,3451189148037917379826813149676709417543737536877849477429939068185767,766317930897634753646095210319418107965627990938004697,309518217960325056939207898,2337507671391592660293560708316,33832178438796863478068328027958493,35450820426264373529644732921670587846403251786777099813264386273150020843,3783299521305122719464814521581,1257883702847082989287178284279,305895129976396709213678840,51428148107903516241925170811689519812109547111209464031915259,36602375933722696133886,766317930897634753647636722980197899106013923421498624,307104351286267039396539649,1524632498217169290331974388503337180474626,766331816322898932263365752666831219707419610955689221,304684728399063642671590662,309520579377813059704040712,6277787238123040548981672069003847294915733832770109353228,305892030851352330064145677,766338759927525437155248347511144028046554836029975823,6277676489913423901881440602640487928891749036285280693520,93547122446337056181690384446689732469672820124946,6277862089294950271916118334165204787187270484133122714899,298632424716995250533346580,20608790240385778732784478795345173,6277862067006871891211082150169683226218316322900534406424,20771683313496754433417803426376986,6277859091757099336640960452475642448941397167057780649247,231611678281133380102651147163694351182004806515769460818702379206371211259174,15542774161088664268239606298269489630354190923359091230945200452135523870535483272501,6277805197055160071116730144507446103770346972209210502455,309521760077504773130825016,766333278002964002826011881545611338146501792101608761,51428123567027525776492616048342109854062703237658093410364730,6277859092853404008712350981258646267122746651049817582910,6277865082452623091668712625009107807563167348677059849536,6277859092853404008712350981258646267122746651049817582914,11419359170837728704683585500971858923086327109,2080055731869835063316160683557780145876336,51428000853633755990589309440962956984664252110123609516977524,6277859087005211784908798614483359144006078422218744049040,309522350283216752083873169,766340951912328932325755134376179674333854571567558041,766317930897634753645689512583137246520641612147338739,3451289536068939175490195251455243657321677069332345214610476314701307,1897311298961018587436011915158409934628778274188348747532765864596707094161010175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 288254973617680441373898074136725858578966156750971779304620465374348202746112224121913307749710507620940639313902939289532432599216394163767408087778414119790862408229253545787005617219419601812832515136892352046222051632585170782579612018583580890694527806861676277910568793047700222334223816663628766361921160431146437927161003589453754296762725842924959038747451346294718667119373146939863875357559922064722909614351911576998688029823487912713703351209004018010371615694213371411093688708142700297169234656248402784501961911743886034647773889021939383217547138101688457064057878655028090759091732941328220236376552612681300276119549709234919502093698998437650259934263500533756433674964995375538671686720749801520116512797904026246337548088917387067754523545818641134410925110751052700836270585704246131383352078445766952110500090590874593909781359604334610820469258487999250523652623812110806825795160253318308903874959315846331114765180394735368653142703662979846754550054053498146987053735093608848283107636867715255826373915502767566691818328752604360162535079802949021978392958883132534076189104585869652805508329002781649355202764818491175550277297976793067022779099307596426083178828933078086072442657159684738543026284151052117701975227990397326182085230190514733171880672006073534266437944635410887541852420943550616954227664100426193800246862226148994073266395333124406843288511549307694153973611371398068446458285236908096646691508671176550957529370626014489613885318597521497502870489710213575499423617965242513625673219008106600379635786553220082372146450227768745787092996159070421263702676332055232724408529345524145861815816698890421232810303611849065835628724599372086322677499774375003149094257040900404644535983550538047196863471278813963352520104530497211280373796144087069969141823114681569332878755049332883348501406567620853841029606009443734391102590183204078545655243122974484364353403584849083573407817154482265688162391180295582983584718965816634370562181517299332459179884634395541765191984729399405660888521606330941249950605885335807324751842176527930745492485024336169842968077152815480744104804232126840905377054046534666618473318839245016608380051255971810516887676289517860645111435176189381793014940496539167902389454648338263616784166042422324214659459646827234148567909330407833506234399901016180511478357527710889247567973228887807547016082798679095681250643319567257965066405897416950073502948074949351905893119198958360910395755816019967069989554858697169499384159617992094796098414179266645523726234391487471441417513770134994427683333840369048988414556608795617986305112909372000813349999202717818757837344368298886396580767004724107517384890002363090478229555696942878084200288072114098593077647941904202159363078610714739722537616784379891024794619703116096309180059474835898097009239422809671866367083247973246737542189273554047702196998780390873058427862523392030349488462703635038951769712707442663243592620351493068704516004800332126645936703049590947622962896480316031061986600)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51428123599955158022484119505783695577216017128246535404170768,51427633117561672141845931662148549231276134465861575031172627,766340221295581522099682947978794408436159562873351703,766340220849457727771655784839771763108814166926077466,6277847119135507894144594799964298889748744083133175213595,766340221518322190050786002787454476178186865124617760,6277859090295240887386881044301693044732751773617752419873,6277802214497031874351959202318552194990791984852321480226,15254224201501719164233330388119075,309522645683385090199989799,766340218976015458681873250644609050842982797955313342,25962128094038380723412692691300031,85080896392775852466333774888106897091,2535592584787124941598073859781,2786652440789950879137098217199274036539645311711557957102421605812480027422011080,2971186667128732985179490135754,766336930597331464150307530058779591935979001629421259,6277859095045790290957968025243084392162781946335917813454,51428221658716955171175074356105059309695340670956355240373968,51428000964381965607230964489133409919643400606326675935112916,3451291170123964848641698261613323363401766670444724765873385232936668,6277847115115664762193740924228621041380247312602877963998,257528946850093461889003231,272037975092747905303883490,6596627125817683281127971294090143965166452014832511233763,276875449727126210991501028,3451274723917629882591807885649814375502631205808452522905187321687781,2505862675569754654075947462374,295005647258146966304599783,36749301304219056877288,6277736354482035236265669941995233926458950735731500953321,51428123564038024311251062854162807555439821052208550134460138,2773112635984218767575747276524,6277847116212326213521200718571796938569996856929262284526,766338759124655051206642873467789397020754590796394225,6277847115115664647856207101632443557415151946105173094130,421299188653489171395685334090156546237175772434660704875122568947,3451292827079329012843399307028547750453518633877993125108459150552825,6277859094680280979152729438723036492222188360903653895931,51428123599955157621059816896491008998742260233138211713756928,6277772283673937831355332598634862807367893922610899365633,353934872533978300488123161896154944909058,9168649468946111891971136759836419,51428221679669773037946751830700746618530011832442031464296198,1372178029283503742182183670969576860200713,28272802098413223272217434979403817977544579034690330118989794597284392728,6277823172431001843116763270543244209361260709419576241946,302259497341767511475597084,766333278315266992409243100789173431856800294138851102,51427755753132306349349048222446956591193890134002917237370655,766339489384922659163414247206150382349335329814916898,6277847115116021595894988897138947274528584562020139183915,421300393955045198608388911559211184187929881008700503890538573613,6277790243337075895435759134689804344480032686385850003249,6277739347637388489954846829116885972451972588840229842739,51427878388695267271782868954977802113908327002688861035081524,3050424504739119251528302047030,6277820162831926339562611414098338035589861811766762450844,6277676489913423901868811963006018335574993760065372336029,284125167235591924536389534,696978713618045688164392671673345446293407,19472975307420825984817018919464864,51428221703620495558359730555704170605516180173774337441312714,51428221676664559181017148365674275716982805037418886620033015,51428270755450424679817954728733625565021846470447646708641785,1897366486871297514845831568599340725770967803943964395283974051769992499415724031]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 7739409837499121105872961664806379749836500276829512833889683027101503036615408431332552105950310139558145546037453534359405682964392052850644096961981685813237290840100107708134274985690800076209626168359444465075677332978835056648062937897007817665148735891280030459445941285526025425912052990927361147653982879759508511368394421052339322800587561582532910812485994698321660982728020101648472471181133738999964032646138025186802980722030475440675320803578001507599554330795564948948110974189708397829878371659374021204793222609665011366428376018862095978306041440781836116406126570428124168021045622320017167297556402809018133414790483250810346372656202349365749625123257277269540260216021341282381764932706140341535654388381551785516081632830751241787202512782464469109746173798941404049344502832334322680608336714506748493357339847782360716042043398325723548589153558296836670067054800226690461961969513193177175090448391713582993859256173831257412620292091902813175948325173813763189627185458613120115333574869615056165238324440850171426873903011250157009826059060917380683358990610915831194970508312564035347303397195877107963091588755175628569014188260323187173610922677981339041775303707592698334843609565427643118382547822715889315870426199052953919805429570190667204593104570302474287579578026647179119531075756984316316687667792026072014940755576214726949747609351850184713135789130634230120985466369622611038446821903626265848782459571535636801567364456371415844641994403249471143292901456177970031924917717538647857385524461790756540868393729919789373504944387645543174125660355513763720257487437309173330225478113335499265590434196749630367222595543004386350331846468997801634598345572993918548969818184819218601510968478836228572299914084585134457335694533650007641922617390146795131473073427655976298417367134537277403257602752952376244198801237982284539391478675019001512523184544969611851796893391918295209225579286366540375341908270901428591237934202147972535554383719573169428117669612962722380779993905680711883367982561636842219441860507698930314964841020410809830018380842189019875142142034739707447050207978355049947553655635583316593619357421785846539985833090379009770544065381288489892355580302482657316151599976613914806896483619967247006924264821342431146038135955343911924368751018551112630868222402392330217123857743673875001554235279534538321119507551029251029201444790713297093829363908477019951657180117606984295015477678349085644182494327514159492172837004612192659362750131935025711174592096244854520865796637027386302880604954645386922193762510847193208588548308328929210951493553702319187452425302766415769331955258194119999044388718300223335460351364682461196459504913592839073884775539033814779260627980948574759621301883262192199141648739362771732431272761825524760065393756589920835463226273183001319054655014774906144568691764723827784936435950202286775602228730335080216501710699428624198842505153391221453463000088159666137926644212798372135399903324160234228417949615557029418251191988565095113825128520915172321043198076343380213174086000847332773996792381)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [766317930897634753646095210327883097460124419659968530,380875690648611025629514484133825099018204124812376830476485081902882073784370,2786699488393645719494669326472996657386455400210449274065542702999942447919411252,2379064286674597871246128349968692600896200275310205739751896718390442942530465858,766340952447546817090490089788752948532405426982269049,93546810192345475249925425858770877574039089754273,51427633138521432676629151237794858163543497852118608372871342,3451282953047575233195001162921294683227385299184339213311283517763761,421296175129582023901174741254936315230729376037749904141649752243,6277862067006871891211082150169683227547418673517417509044,20771703149551159750201958556512445,421295371047561678790476868873113185239761888179884833657912078526,3451274722712352777639713355523683194655087364100818058341158430748864,43292821978331578192669522571678145833004279507441878204506030684894965954,51427240735845486509710117852197177649182824229108188244652264,6277847101230105622765201205077531864763742839167801143529,766340584351424791407602801534385158603792538842476780,3050356800613450082211859149042,6277787238123040548982336845419472908127095471193082605814,6277847119135150962439366616662855926577423809851885400337,766340221518588974084989179394151591162643177933156629,6277847119135150962439366616662841414596585140534314840343,6277859094680281055375979629013252308018100425619733262616,51428123599955156684303291323702175171644141890877393474990381,51428123599955157620956368398409882872641452354468585267310921,3451292827079255423125883275173377710276883908241235915507864266125651,3451287890565583462500912163519519214706673953761615167698811156214128,15543218857899466764645347128396614580722384037934860577929937849591665578165796647348,421299791328806575377693788668604539939897731114342742422015226313,3451189148037917379826813015610874114765880126437342949579826346996170,231612009672812622258742855912396529029643965052568321369645609562749419696590,371898524059205853145492446880661365728029512511182478784789548506887140744024276457722523417313730153358255429661156,230178781963367680677116543607466212500369170293233319245108675424706940603781752385351727309643247197100916913334718444293894655]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 54434997048529562926345351427166193105850645662020444900188629185677762024093791763151991915745537902265654428312738260366745957675655538804163016436522780989081585300380931719785786569377965488098385058890495391527435206477694200039428356575385828618788288050216759933211611188368547056292822137023203370629147517503155195792182922931116404605265183480901566779017203368563459565451340644941591255053301595071814143861072775283531770048294756734744555822580850364519533949527310987458798071220925864689855766447504965700858461924104014302108285775557602683437889418434677049409792875615475693291838352269064059908432545894635344785791077464649414659281758772522772703507716498402707578555008558239871007231372263985127013687682197970253731187848460687527976756796697635910478047874684918782595833210226004873604182425047134716841560908849314682676636946809322933679469139848415136916814406352877093671209699174713105010481718244415941157143045308349100228202401360915446532071371708543264236653541000280178366903219533777777844746368950003037771684010743252863178716131355000595661542620186552356747434020588259498230318289992594271474555330005928670619273184192881928924358714523367181149640275369363894913767671808538875220006495536561728265660390255173744520131921132556472390505824182785280650996719188634818400333920799745341740022237665442512836206059609725677802751834539207501984412953283015090815514202078179321619591803030385119207983840048217401147628262800977366855837514307318792282713741549401069611832615368442348583114245728581847933906350450684139231104320507466280592605149463538588533681068258078416363641604155398557918343489189958452599034611113634887833018095823475538065129274530213457802916180390156533222086455581167540020652878257958846353296114839340518607879755159387580238569096614548764408333045523427286578364270562475059911140496505416657839093072016560899697530405287476562204582464777892932000238451542863992881677216453001489804716178869853327615985629800582968260076408637603244073027114447181992629591844068894848899588909858248290674050545904718192748195542148676079670486848759925284756391264694397893163757787027546843475688520102616481812716975943892072286078809801140372443257429891234220548963084345376619999314213988002145208792365985428449697881628042157003830701171120395739655160726828314937899518535397874626866711510380760587414472261788713111283843455726847581505627700788122325646470218992388406786341782441150971848865875476770089021443963225529731866552156090587059813752458564664668277852545020277661299438049007877059077188295036005102426438037540898352861816122193021844669639620666652202377544401845596206044939827492936296062525414053935153657291442809577725817300807047492559617452230401742245585795787217188462531029852160762780775672329299606569961340293293899852822644058965486895927614522285703453746425034008028978937250321757680860608535580512511915398058224918013)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [766338759660052607719649245198100758617747205242794789,25962128094038380723412692422669094,304685908990877878158275367,6277859092853403943378136532438461282154822024150320984875,766333278136817474678032235533564373725862135759942444,93544669299027679888389833078996245877978812920621,24339961233939865078005010831356718,6277739347637388489954848370629538287253618478343991374639,15254224201501423926194560603796272,421299992220591018794172622985072784906449072635984694728979690289,766338757474378127778955284664820487289753571545101110,249915310332807878777754334330743436090,51428197183674303506078617220614468943091557221015167849247684,51428197120818041087751144515808574853307490022982579578516438,421299791328770642531412679386127191023320888854164894275647878110,308303831273912283930997727,421298987786077979595891038038898533707609554991250178124824163296,51428123578998684706615474379579409609565554357683428227593193,380881433764296430946600801183840067383285272955016369445700750115079621751787,380893470409925233689846087398063878515674347689063834599852953557325927724012,6277832135453339354319319286192010865068226172450950657005,3451282950235139284884835095653386210977857112283512822308569775125487,5284768307901803978597353829550554911255405230232638407457638399652849,2436545287220307378778097267698,6277775271713767745443966498590803653393279605956301599731,232139881090491981160166388,51428246193615403627588576170068002508926234017666051897340917,51427878379718357546356793381457550062874711115980322660201462,281713662087026933195387895,51427510505950166497879609010085562506216636235895384992691192,6277817185389633578493629795369638564666036523416046318585,51427853853795354726622361328892722123582566959105560274056186,51427853865776745149461103452326530382190655154244895261373435,6277847116212326093739149025240604034911046973640536273916,6277865077336965680812944656903054130290488815561594942461,6277859090295508354769140235508136908037098795033932641278,6277865077336787274851356411917921844544307628669547099135]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 14448743382065568228391328496548861652200095032469605521314366001139102287129976792268725410220818758097963550960499267535259884159846846647478726876616753257613413239572566600530502709319238817547289400034938530981475141885803779329127200537288895020381260220040011702696953736054409716828923317695015456628146143916677525503441393572568048616597575087370190922973190976852191226701470958074799088384684958280556130083374451929483578349930975721974388956656529951407131967686822791206713791403217935800082013774648734563956802490450550421249468610440168358682011106386822299656108504719734004344997567716665734783934431159323748190258576563542780752827317440322842619120158546678091130561050779969274915343302626698499930212137854466327461799783231499782293600528779532026957447460832916972194512981694118671108278183672204980158521729839585365957329578559883750194539782501458320560670339561602848055509913538048947064499251480477156226405307974058740496978378012951602169000013813864250305583394390421459928076999975690075792319120914737785093387739829682009522720514603275734407623058727596678094778518910303773744220685130793499964884687572348570076367007237856848380114773972391189769091697135881875171191947525640254548926169377017707231454345233742701370991368805734207856458022844555956262555644619462086619743829121139774829652927827771671983039569809054278846021568271858982556025173097255483741796272655125292408116889873743110136175525341038479725468405432567824099136257817248205762018414077381144794552581324659521645344431745102540476654848811432523984804198029201139816331120648311079449549001670897320300267148028850147996831164983241117287384117387764839125163049615179496790052678580231196237338681359570288240324374412537373264594716708993261833800649700629854383693127908805987133568742357928140863192716114542128136809354916503704570124475582956458164453552894325926399549948606032590497916359842610785131553018676659729456480823011684615666475126004112810347536240996329032585892341033560876140972193316585750188922522356648241019024604741588109319681916488190218739385713182745664836841879171491150857551271124634313986803956269009235839241664474827272817937439641760427358034750637616168059657350601657511636634417508874513814040973474252167723709546858990295459047393509668398281533062723306898249791632126057319632774328621850728692422393327000204616468873386432199798394681801778920244504188960445720108398420095315300368798880582474437978980572020447331725450034535850025875050580668650076711804414509015740243473751407231126582315738701442435942298347219741271143431954222581902905622611429087033965301104237700013265258466262765832911872359412100591454572691079200591618947748250605207566678139676640419707554820012247522671561600062384098970925691489058713788741860474354058087313088357338021102653092438704467946141338071262222128854200005066342540932282577651622389756808809228)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766338758946249089618397888306484561012208357120193537,6277775271713187904290068280675109911417842713508705514498,6277859095045121067152192352192414185745746828577641640963,421299991901754106350060670745643432620175418905077251572602188804,37488251812312495731718,766340949726834124133413739623012816988093849812644872,51428197180681148152824928043970736299388479693955717617464329,421296175252274456447942974895421579901434002379405479092222735370,1897360154380558010573662599283655731025301941114475603191089590790820449591014411,36602447773617727255564,6277865082450303525605294815420718390292632429960623338509,421294366515112613972958571162424393756494166564358832979654784014,51428123614922394952209068109107320410068717745610339462198287,766340951377111047561020178966019381617924733066851346,766340949726834124133332530756435696024046068754068499,766340949726834124133332461431793496042750674403111957,6277859090294750129432390194321324693615828750742729307158,421295170499116105115608898119568068095120618514404930112510538776,51428221631774902791669303006044172252784410935977456222647321,6277859092852690205194249729901754650925141112201694983194,51427535064795685594114923736654032358347965654696280638927900,6277811196886094795743760659569356581021274625833295983645,28272734691963934172241675307207651613810387055377148623315051652584879134,766340221518322190050786002785031754382349365339796512,421299992220591011121199682456915165573282992687483489167418373154,249915310332793356762895686434809459747,51427853853794258600394363151704069359958029746840818324648997,308308849310788272138171434,51428221706615113885121712474546362208311764369917658067678252,3451289536270836372797796252883856305003315822538010363091223334663214,1267796896192209237516976698415,766339853600606125956143719536486129436400822468785200,4314012754481899964483127143566520043135491395669680333533042705216561,2060125676673878196547737531442,305894244352561382026785843,249915310332672464180934190516688696372,84415146342203068298693339351452988471,51427878367744640007114038498344311149638383406694181318734907,36750094003724708787266,1339502943121999288230386997679191204738115,766331084590782140538634715304936746595743804253582406,3451282950033364786005227203062624387880616762299690528542339684938837,931097635250062623211865052647607013356630,93547211605759048801142002520789612603887825761431,28272990841079769491482618065234991178667743136745377617890747548240753816,2379064286674597871246128349968693697156216435051475558063796732091542039687902377,20284657932486665673483461647053997,2079954714274128687559286910703878406124724,6277859094680414680175422541335739049114855524508837917944,231611788816937756300873443316720430964949354222804116626274631312785464931638,3451228645169097091701179277553208462712735840381607839755202072982839,35450820426264373529644732921849080933573846349163225075764019091394049337,93547434613211034107373388859177875806122723816880,766331084590782140538634477580551109350053573488326065,6277865060162225144900260497604913296190559462879571260860,4314012767138106353424127125948863123690719860553661210655701188228551,6277865080623426478941666167784954593167828456463775610313,93547479525041608337676404373467787069963193595380,421300392998669202596688934639141719626504916069156000316429481469,50222895561804980762135874180275600628182858245918715237971455]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 8858982037473292087324760490289555226340675372139270401390925876119506932130246308361037141926509554523557499438134100105921385439239728012893095016460913411768022096668834841632439454478247338352576411573107034256252803797055430714764643554413575252215105836420075034396868375418896708664043179673227689201784109365950353215277224763010932197000414165940369502718764175726374086894870125542021236865408246871171808272464065124984422335679305014839499507167389049654582479364432873669979929723557266629725043327588528273947116398919375109065050299495294623016195209100292524056244070137371741284338014588859730828370226177919859272634584014690727059390644454868198193078560686945572837975475748655950529078656350099052452538520144773460704660571534560288718804874925228907182847706134812919057862028677314613829609697521081115126527610514923776231745374929500419842430136776370695542322706049373745961748887267144135328030316609668073028692612282452859219754277881385513813290121153013393979072276491139063741961407148172545626150211139339251712758622586887537679783689956368673853519040077424164501392577391523224455461896928111939543265021207087248986241970944785954278765769016193222178907528826142835433903491551617947387388652780188812890817135189104457312732089101569474094861075082585865184142316908589163855905860787900656460883200798579106834227003040706656282227234836695526347436727158066809769449652547043283243512303364752087745232881135915407093841818329497202127394489948838523901793912583486231699213319398097578175469492280402097790800821564426682746810866365401247863389932337465104349612629163594070855232047959083177312617771660194470719357188984742761296886814416911353254358479926492940746911562747025418228907296559588882357605034967562200621008152336682356921218171952850520175235030121961879689884682377611357685632395136350112830235433227673538315003567244293971166166085170472371774521754807337274845359333132279261212472450116930591002337556947081487453364456044747340422616191164104358702993124315099209324356116720673385118745537337169288470311260942022255953510077662153090177790017414738385007893547325468195838362601770472653958545833735862504839793007379032174722354120055458055291086458263268566708546821797745659820749273988002413709794322675357842041885156543143646554771354407113582281728820847495395533897384658148555698518189292169751340662461721320802525071918461828030008970189850275555761248027510306362455729818884301275747305524491497539625360665108657989194220794434970501101783700223062522671047025573587433880866320062170873087642413472725024252525550453908516643108642249989459374842700042346422823461622193465648971716862479184878796387773573358691652244319915802967236100512706626730786057509930786551622008721606008542051401343138053373044123924130047723886409124802448738430497629110458650691038636012602481998380410827220001122272302233242033000999126545726762040940917789038744735643532845118407448397159127113641229200147063943487311355418136488303408284552148381217569827093409947388908256657317014748584786057120561370953697600908922123640134192374966425407862754974538451532160865059811803782)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [93547479318149929249745818587736025751448121030238,10385792179645156513637660393420383,766340949726834124133332580274037266592551747471062633,93547479214701431168629606887574806655683439933038,6277865060162225144900259767438201415096941973481693951607,231612009659311254754648038415655809131071836813252389305099631882990204728960,766340950618885710810978992153804960347880441863517839,46773449806560135522693736198310859043419420243661,766340950618885710810978992167108014520249604220696568,421299791304199830236553144937723336229707523395997739253325150202,15543241093599875668766137876976267700967268574649702285423792071825642516765743921151]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 8801709407579938354528859808177319418543308321991711597792853613903955214601882694320120839725448420169994210543218493107105450664569134285753350919496560607953886151251928439631169803246828216301204908659539581614153917539053658626128355234162852065216969783207521879878784035185487902247413882416299068118470483338237467215146956276178227874953271809490059059642772240298636992442750315603693699040166075727181592420175626029386727058634818879907598933744966158366532523584034264426968956062806753281817988848829637353892870834314798668093338034137027769694410952575237331587319080786021092171521767461164753471013813448456445825579608096944040013178924198939836880656021599630247217834870794662788705576175777686780010191376434833338459150145863674879077171484599879165952781994916487169758476727873031392497084794292229520748301100467707431851971091858221197523450864229137904880093663033807372200171118252952886677626737006302475075545249410895797612670043618019034347622325388179909367019039195467083831271161717311994420468109141860778020165524170538804925592734459313132140687666164354120882964142581641276238480936946850515398313911859580287125757814814832258229807785023999853484348992585277824691955862958537616947599458526809328461201480789132400972319655007784202985906140418247995631962859872393590858381352254850760773221237628420708976005797779940149617201908872841615748748470276584124830714574796773350573751149380063688169293201959508306685752676807896684806918547489466198510151250644000615688067752509344678027535152189059597403649197346582675451614695238134286636944070719710603856006920708869406226019322040480535303926050987435749539559999439617746279453712820260052425962194258276159410499348138408119635698727003502005838939948783999652729257195759904565416114695912401680637487682832680461459350482139042691709656673154883594287199651524378902492301501992682127753775980737937796537338891969610928259797672122117563297517259480650548868049909718751814828157822073499993773849515404103804975582891157758229846080043749540109747496079001818854276326340176985957798942582376509175240341172936982679191054919018277810414597765876972159403780673211217000460145629063227100360635893683242112235107926478553944680447438012686198745248298993233904812140472924633839101229011850000551649096488434811029640606579045479358437194458830848072606425053186113260193323876924237806099384333452837128967977179504736822534221139011667819599747090410833581318918971998977965114902068398492744312853908184034404018749895223371854216614901651423260790682402290341408016774291724466660501985188946288306309474948993600758505174968784090298759878136138929561853096219544188595182957584950224950837915879110774069201320741613735429981373698852830843258499491375008019949515197487427795125402195766959162080)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [766340952046133403516938873212090929815389976755746935,93547479546819679820616466035123761945596359129236,11419370021325858296950643546181422156271106218,3723878399419406489255348451499,766340221295516187885234127793809440511532663376754860,309522350517454505678583985,51428123614922396022786398426610889266050266254481510796409011,11419027014041464830125708208853141589064988852,93544669299027679888389799220366397436773994051765,3451189148439676422802337129267224611570224292373194838993652786313575,766338392098968795053225496004714248043296283145058666,5709682301696273456530777796160423772669622639,766338392098968795053225496004717642244205845702556083,6277844108074752369076023263270580433606585720442228554226,421299790862844107622530407418364535982558361120724953967168371189,57422820817671628581783161374388795625250216410830328803450562567208660198031744940572461594291727799215255730687]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 11538549512592140244795047255059023078355976818433058532596383375079936956617021441873280658965179192211027988291169676881465720197544725621383974289860995266175733106141896568887196541020545847932350151123707306849905279028909425802811492325844326982339406171548708765743062715111079852564730396012109563009978353164252089647059151956357688286247010559810103892057489354849039861575962439406105578721691376357343091335155799972449234911606725226118983249482385168658696552096072781981890298042614751239597958860522826721172184869736371404405744246065447663744968584937692970970198481079288311731617356265825928852202917350699299259682732283500214416090558692496985807898800379271962966988238629166926956739490808793939979096208249181245675295224516230014790079991742159106444392722837152308762392304524739404825323069851777188310911615561682586233706057793839115211875726873750754344462176867109500684202447936089831858352442930710882682405746493127421495214500580572984700158848786753832194992666711057226083470424823909887944284734155440512712865007033453839879715896714776487869833781147546936469138338005568481405646946588928469922380758652670853738152040113235794898735224974334811559776487140762915017365086335892633801043399835400706329679729622888815024664925881158670338598031519626412085589750836300010781644872497808778535875817415461017173967750261489347276127073769810392837771187122206300703476380670683009311514070914893283990354487595535461095194122482995447615964651837693245856952357056820207611099712427155756908839558495389538812889288761138889836054185498279437096757442765360420591249425698713396230656182709820684607331498597571661508554467328064117960989223143784415056767480711629980707587630025945953414157103465681542991364330091227220526405287205697149794503761636149473538521568692229456184104897589768412054108639265632791198593099584123304465595182773875877553113109628597368725930187118067521875809712089185672094040578025187130528386791089160170931935754266298667522654169016225009390375280896338319009489220385260479802227679559415508801167913375856714789498580550858839153528781465855622854667375728050727586118112946226183687708924442216644999323927569886687563599409714637428627917747685535889458392417783706031200663744710249423399218793092612432521558931158507849320514218383271430669330680946997037719396763489365586193641770531068942526505160392725585884668396253772863719558057521010091268305854506087618066901616371907192839719751012984265953960514322143038451583734012473193656247567005522165793277386295754051365719406629188126779275884234915445705174084607733477217816522858452639378999447545597688596198539830458316870608780632379037241107641331466483895603975347145746465485799905464188711708196512583892364695589759025004421904572173998239431128162977397393005059314075814315336900019112)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6277676489913423901866153506727187167460956814765055752765,7871663436279304145323523556939992676591430872955933211263,51428098933348371407470782572712941541361812388207168509492219,2240520210398958691120374156555622438415666558352136080170170968759371032740040179727550973873097403936502160419431160950853459917823]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 685508347994219340630374655992805461495184014371563931306034975017483375914237059855749710620963343869996363068296568632865438984143376549055023582084748673589106911803866584562138785203829087469808362833518384902839336888804038560252953229562886784676675989377000239810011829382493494955724102506214513867372874415351819142593514443568716359774524006825311071660143618047527725455512018842796010080532335510943259223971721181270961172806201981994748179438886386529011735608316844481979186561108894397623306867670760906504568989202424801118446136010417009693685155902809393493907415813220311161152423562718761801181200523574040922057664942005407400978468787382868666447487015732938569515984577248969445896578009256770109775669381379665928489175587247955505545089269207498259324190102313222063844035581152238035090985094015174601083031990807819937530411681158799912087383630772030566275775066938548684338970677146604702494998331942999771756387155199696983287852529058643629976397643126904738872560322214366028742774691135949370725133163233304569199981560152188146890594742219801722995935516161971495936324625272573621720248906473788574459389709427911190208292659598295052021587672374283413062643210851701626891797240167491614355207757132831189494926682235199989922305814904786905611463307328159126112200186241037724165259697681254432669110529702211092082996084227674141016883958688489196931275833630134966027822329617062960037174616317987448100755116037173540869817494928960958156244662215282133016797662069128935296567619266438370019196042159843248988307778294514117107198792979151833576235355123060247913971364224715248098016814024377588089289489177528137400763923312422278114821545550347838584484680130021725813524831155559961960607239614256232542942783093330411919396455832085968123115095082635142782137802948788232744335537160614522611650663001050144192269543107102160625858996376229013020042491275089441519559743022449001355822157908392176000341705959862043980664961173111259546558866949320284772794789374755011771052693281175502270191324274676494091376798952134126967457590869071768198245323695366463121923707723595866826696247773968498364969088084222392310909378271932105033671773818383583350608431220378357968469915955936245295253321617221761495987597284690520788901049535723943842750582432613205407720576464595382455648146089346203936405208438809503073943443298042825679178958350232315646221894262936110345767208433452861163909061471761027405935634066808366240012059267851164746478721313705354908987834915522071796949842190043920372287308987907846800584661446754642581661999177196399898208713663113054873838601497644706984204507045411280244561069408446608988619516533396827944021473947557734518589178847748600031029231379054004789080756979876893366143274713613)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [766340221518322190050786002785031754382349365339798593,421299188236494724854153711310690496422891247698380511411342457924,11419027014041464830125707912642360509373660484,51426725805370768604207308920265485742212444329044521380003142,302259202175839142352338247,28272572879620352732599560762386053297378078319835776077108986899250593098,766331084590782140538634477580554209339835266488384847,766339853600606125956143699689550358527223302611844433,93544669299027679888558198971773123661208418041175,766329623089144809635716501716583715399134019757063535,93547390213170456800483529922314822098351342009712,31436639010990706179441,272038565460624654140489074,6277787238123040548982336845419498296159603188764457090419,251479742346921315980721524,421299991779187397290149668161783708107042913328210070720168115573,6277769288691841335473718653472567364481513590540704464250,51427878379704473102390741038432568197586422909355307832753531,93544669299027679888389802855850755551832938167676,766317930897634753645689264995134112423603032829508989,93544669299027679888389799225088799948440658296190,93544669299027679888389799220366073168802582674816,526612885068591304258194220484087594166600388036934147532785237377,76737569289856699081030555395749354428427275370916942364065154,526612885068591304258194220484087593691227785288301447357863345539,231605383173952464286033938234504285574516170031023384957866400011577176145284,70711551623885485547748197549469994649625463575005202191007109,766339853600606125956143937413933043663353393970462086,51426725805370768604082065070818574271139166758275626868981127,345608540674826960786882245703383627879269889168731489407651824054260812529032,51426725805370768604082065070818574271139166524084047124675977,290413120931957747954849652095787804828639701544369574958959562022893315210635,64283799446849524445580349180186473839261204258819262128897420,11419027014041464830125707912642382499606216077,6277859085909085556910621425830595519469082330258908429711,249914985616164456494695422983499201937,6277676489913423901881440278042702482206316739775926943141,284125314881619706343046580,4697649649582558364008441487009907018728262904009424291229757106430631993777376884848394255593376840722234825,4697645165991244568329780012755945034088555467235692271787531077775516003159164426353390283954284264559001047,231610132074254018499721056724387461659309396916578883924433486856438802595327]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4919468461647725952914485457877797108448940849614428786647044397887176567628706767700771906996685478870090842015718387192223078029034102700864814155182681465811917707482718227201515894756897366112227548379664014304731998771229304087550374121647949332176135195524522102693231908423754930325118353909267563553814599019645835085843484164929339965725504588934668079252359065483256411469822894428144240024389646265382439895319334253440031290197394202040266293503883541596789018359069893298574214984934496625996684645328606711989673508996517784450746389396801506158115374021519799534473291998639685180662930931199197527239031369487848041096567964946840477772179404235910153753781319541793100467744805119839838831864590734998144686912540450849484020276954276611121673159400185078263992755952758636680181276044298886587430339161664516623952524874568265306369011418481561012816989355336765726803406016473009988686222730383191234128398703918728869478597884461043776542183814768974403391231918317940003311193726173528097637470658425353610054665366245172615526338468841408286067064923393292833030204444938612863669545825364222387894160003491944660735564011105762198187397299644059521321126474276419900728741709723932196373233814355202945270793553209601055523737392233074111513604043094621603358877087293737526508872548839984095759449499849944987447159666490065696882485904211909418757226042566744555254080025243010946693359340234993912519963404543541776904630075166299139726420363044503789319575952164654309079446166320293906145320749786927554600928138359768158634802651798897148792647202619158422424790052855105811902713024114470182198360701818021127761337893657773761156498085313992450058982151435188361001126376710507721780891341207498930000390863591973716573028112759152042035067645371162221494859961409415037067868083969644040809828138001642829609641104740032229308732993454992937457019587346368384002945497988664098748237261458379431931475657942773736645839365602166297986230260786462938868497914353748882494620301200129498630844077773684409080655164342424740673753643108318249480573383306451300730829431264246635115153233813104554696118288027134636908179232908172103202725991683402239926885051158600593992028163908070941015074327746613667049866055198659723312326785869362323735931113854626626742515222642496393382887373550809671618435765429555612112221409333909269834440249725424986735882011170688588428825525739451910511935961980246459909143426055776481147513513977415907326131759698435314501429414864373362874709048375039121501993329837154459979208178271741233298074768179740766923682724332956450595876095433188509892736115863521284199263491136097299261307670249059777777945651461923628634463056986622124946585262753329594458296125443717619844893437143426726279293541036724247623821076096567805621904325148816718491013925142575801747533397937659429958915807078900374644251079942613684129080210515434063416399027589376161163262964383814550182512850292685049733016085764132973170771851222728163691492159636442772971188)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1393924196049983499771204579179973500518359]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 472 s23 15872 (Replay.Compact.unpack 472 15872 4165271758740649472444002022236154888368762046013274480505580584865106042200684777966180347138333437524871990609054892975825104391498345012286086712767114486316162721166476087483745628992799726873019126207757027358525794306464427176372594161216145299486354373470249871523093681690147910362886580539785283532072631144492290111660577088300978982616431476459171221130855321169709518991164132281218072033035283276459040338120244192151615046521213978896462997378790458222144520450810866894610652361974492944140737903767969683320495102439838469193315381567194620050204424659903886071562452177514032395472918352128710006308760420900381417298945377541584842013352468265587170218160879201899635404210109097032015451707334426293893588591175289621370992208501118358667448010066219003316785398875477464011084142912920771022737288400267108602788622271327394589672656143145501930788752716471971884138844356933855580955836633267951892202453776728104465968419216290599006468417745012521850272338076854695080457388420019069917073119577294483997217349965804855582858133827610214575905459215776682566421814239113490635045377047829972142023828155196973223522175715388450089605725262065835793908492291430663695282539909454933575690813398160706770834459891969676966527840064462850268028661315589525694547843978351250471230284933097027638059151298062788694369623703426835740065819906263243730298888255606467363653909295555433044668509946345150906714010581207184354486591674899103917938268963221595987083735034954207161634954567170806038320410477783313929844918751536116115595006567861369503425918680104591384964454451928479565763215332879436433950348430836699353912264512104273853497453218427926346648048569528962663148187588036108810876532795793104799499268804992528484683478752368258142033692873260416250495732387714834209685017601490322749828229353973387435333022507002646125543892044524345955095491407250259448959660873729110276733325728597050287175526147648986849016433990786010881951104832820382477378103619730450936129511243527157580272096558256541834562326024281084357071681820498879750157325448194780381177690232021464642248250279802027590250863713396163722268983564397205858406085870533488543887700912578113602415464892857368241077581680357947410116631622702352469462419788405830689845363218618854205114282418479374153469425513990659816834809807561689858137814245793643262918980119132450972101992348495384572730298130562108290929721718587193221731174116601040698599234069554951794815325526959613582101684676316709483799609926727117568429650394137673165450530846557)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195430448824996276704754269876636199170913631375004225427734528 := by
  have h := step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))) 16343
  rw [show get s24 16343 = 115792089237316195430448824996276704754269876636199170913631375004225427734528 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have bit8 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195430448824996276704754269876636199170913631375004225427734528 : Nat).testBit i → i=41 ∨ i=45 ∨ i=65 ∨ i=124 ∨ i=157 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=192 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195430448824996276704754269876636199170913631375004225427734528 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195430448824996276704754269876636199170913631375004225427734528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195430448824996276704754269876636199170913631375004225427734528 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=65 ∨ i.val=124 ∨ i.val=157 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=192 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
