import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9866109059)) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033266823171))) (.fork (leaf 39034206347267) (.fork (leaf 109410601984131) (leaf 109411004637315)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 1122313))) (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432581) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110511187435657) (.fork (leaf 7379454313395251101828) (leaf 7379454317793297612932))) (.fork (.fork (leaf 41233498071043) (leaf 111609893707907)) (.fork (leaf 111610027925635) (leaf 111610833232003)))) (.fork (.fork (leaf 111611906973827) (.fork (leaf 1155085) (leaf 24740957921293))) (.fork (.fork (leaf 24740957888517) (leaf 42334217805837)) (.fork (leaf 6346382602072256233604) (leaf 7527046286980775231620))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 25840603766799) (leaf 96217938927759))) (.fork (leaf 7600770206283894702214) (.fork (leaf 7600842271574514024582) (leaf 82208726765350394861289480)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849055752) (leaf 6493974569610265067656))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 83023128322179) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 98416693764227) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 29138736029715)))) (.fork (.fork (leaf 29139004465171) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (leaf 46732801187861))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 117108257235091) (.fork (leaf 117110136283283) (leaf 117108257235077))) (.fork (leaf 117110136283269) (.fork (leaf 6641530511650192507012) (leaf 7822122132367603810436)))) (.fork (.fork (leaf 7822230220957683957892) (.fork (leaf 1237015) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 100615582834835)) (.fork (leaf 100615985504407) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))) (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (.fork (leaf 119307817394327) (leaf 119307280507017)) (.fork (leaf 119309428072601) (leaf 6789122479188201341064))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7969822190145161576596) (.fork (leaf 7969822186296669536392) (leaf 7969822190145161576584))) (.fork (leaf 7969822190145161560200) (.fork (leaf 1269787) (leaf 17044376608787)))) (.fork (.fork (leaf 50029859676187) (.fork (leaf 85232590957989897410068490) (leaf 102815008776339))) (.fork (.fork (leaf 120409073901723) (leaf 120409073868947)) (.fork (leaf 8043492070650799079562) (leaf 85835946946058649289785356))))) (.fork (.fork (.fork (leaf 85837127663781805736280084) (.fork (leaf 85837127663781805736280076) (leaf 85837127663780156267462668))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 52229017165851)))) (.fork (.fork (leaf 86441664369572614550798358) (.fork (leaf 88521357615255) (leaf 122606352326807))) (.fork (.fork (leaf 122606218076311) (leaf 7010483411371519295630)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 18144022470681) (leaf 18144022470673))) (.fork (leaf 53328528793629) (.fork (leaf 18143888220177) (leaf 53328528777241)))) (.fork (.fork (leaf 53328528777233) (.fork (leaf 106113677910169) (leaf 123705863954585))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677861009) (leaf 123705863905425))))) (.fork (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 23641983311875))) (.fork (.fork (leaf 91820295217283) (leaf 94019318472835)) (.fork (leaf 94019452690563) (leaf 8338730055520019054755)))) (.fork (.fork (leaf 1351717) (.fork (leaf 29140078338083) (leaf 55528357404707))) (.fork (.fork (leaf 55528894275619) (leaf 29140078338053)) (.fork (leaf 55528894341157) (leaf 55528894275589))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 6641602578041397330052) (.fork (leaf 8412526040113757855906) (leaf 8412490009117514285188))) (.fork (leaf 8412526040113757855876) (.fork (leaf 1368103) (leaf 100617059360931)))) (.fork (.fork (leaf 127005875298467) (.fork (leaf 127005875364007) (leaf 8486285992611741450374))) (.fork (.fork (leaf 1400875) (leaf 25841543503907)) (.fork (leaf 58827026571307) (leaf 58826892337187))))) (.fork (.fork (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243))) (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 26941055131661) (leaf 59926403915789)))) (.fork (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 130304007577771)) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 97318524510375) (.fork (leaf 97318524477583) (leaf 96218744414351))) (.fork (leaf 131403384971431) (.fork (leaf 7010555477762724118670) (leaf 8781505959783715651750)))) (.fork (.fork (leaf 1450033) (.fork (leaf 26941189365777) (leaf 62125695688749))) (.fork (.fork (leaf 62125695688721) (leaf 62125695672337)) (.fork (leaf 106114751783057) (leaf 132504104607919))))) (.fork (.fork (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 63225878454323))) (.fork (.fork (leaf 63225475784739) (leaf 63225475784723)) (.fork (leaf 133602945179827) (leaf 133603213615283)))) (.fork (.fork (leaf 133602810945683) (.fork (leaf 133603213631667) (leaf 133602945163427))) (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 1482805) (leaf 93089501971846011145191444))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)))) (.fork (.fork (leaf 9002857885867424759972) (.fork (leaf 9002857885867424759956) (leaf 1499191))) (.fork (.fork (leaf 135801968320663) (leaf 7010591510958326464662)) (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142))))) (.fork (.fork (.fork (leaf 9076626847213796245654) (.fork (leaf 9076653869361651826838) (leaf 9076653868811560468630))) (.fork (leaf 1515577) (.fork (leaf 66524279119897) (leaf 94300641436780481776779288)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 101717107974297) (leaf 136901614297269))) (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 136901614297241) (leaf 136902151184537))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7010609527555859234970) (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082))) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224227823600260169882) (leaf 33538661785629)))) (.fork (.fork (leaf 68723570810925) (.fork (leaf 68723570810909) (leaf 68723570745373))) (.fork (.fork (leaf 69823216607263) (leaf 106115691405495)) (.fork (leaf 106115691405487) (leaf 106115691405471))))) (.fork (.fork (.fork (leaf 140200686117051) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 105015911309487) (.fork (leaf 105015911309471) (leaf 140200551866551))) (.fork (.fork (leaf 140200551866543) (leaf 140200551866527)) (.fork (leaf 105015642808479) (leaf 140200551833759))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1581121) (.fork (leaf 7121298999747529801888) (leaf 9445602264933595545776))) (.fork (leaf 9445602264933595545760) (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042086981) (leaf 55531042021381))) (.fork (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (leaf 125908377215173))))) (.fork (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 125908377182341))) (.fork (.fork (leaf 8412670172896167502018) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198)))) (.fork (.fork (leaf 5839069255) (.fork (leaf 4899528711) (leaf 5839052807))) (.fork (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)) (.fork (leaf 14430052551) (leaf 15503794375))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 15503909063) (.fork (leaf 15503777927) (leaf 69521130762156212991049862))) (.fork (leaf 1646665) (.fork (leaf 48933166964805) (leaf 40136939708425)))) (.fork (.fork (leaf 57729796874311) (.fork (leaf 44535120453641) (leaf 57730333745223))) (.fork (.fork (leaf 57729259986953) (leaf 114912455614661)) (.fork (leaf 119310502125765) (leaf 128106595147973))))) (.fork (.fork (.fork (leaf 110514274869385) (.fork (leaf 119311039013063) (leaf 128107132035271))) (.fork (.fork (leaf 128107668906183) (leaf 119310502125705)) (.fork (leaf 128106595147913) (leaf 74)))) (.fork (.fork (leaf 202) (.fork (leaf 6107537483) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 14698520779) (leaf 15772262603)) (.fork (leaf 13758980235) (leaf 15772377291))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 114912724082829)))) (.fork (.fork (leaf 130305886871749) (.fork (leaf 130306960629963) (leaf 121509793849485))) (.fork (.fork (leaf 8707854109071898083468) (leaf 52232104534087)) (.fork (leaf 1712209) (leaf 62128917192781))))) (.fork (.fork (.fork (leaf 53331750395921) (.fork (leaf 62128917192777) (leaf 62128917192721))) (.fork (leaf 123709085556881) (.fork (leaf 132506252353737) (leaf 123709085524113)))) (.fork (.fork (leaf 132506252353681) (.fork (leaf 8265082710607389065360) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 133605092925651)) (.fork (leaf 133605361361107) (leaf 133604958691475))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 9003002018649834406084)))) (.fork (.fork (leaf 9003002018649834406036) (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092))) (.fork (.fork (leaf 52232775721031) (leaf 122610110881991)) (.fork (leaf 119311441649815) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 118211661586583) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (.fork (leaf 135804116066455) (leaf 9076798002144061571222)) (.fork (leaf 1777753) (leaf 53332287348821)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526963769431))) (.fork (.fork (leaf 53332287348761) (leaf 66526426882073)) (.fork (leaf 53332287332425) (leaf 66526963769429))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 53332287332377) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 123709622509781) (leaf 136903762043093))) (.fork (.fork (leaf 119311441764505) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))) (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 136903762026697))) (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136904298930377) (leaf 123709622395033)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 9150593986187843240136))) (.fork (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920)) (.fork (leaf 104576584825608357357961242) (leaf 122610379350219))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 121510733439179) (.fork (leaf 121510733373595) (leaf 122610245001371))) (.fork (leaf 120410684874907) (.fork (leaf 138003407790235) (leaf 9224371956933029675162)))) (.fork (.fork (leaf 1810525) (.fork (leaf 51133398294557) (leaf 68725718605853))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 68725718556701) (.fork (leaf 68725718491165) (leaf 123709890978005))) (.fork (.fork (leaf 139103322218715) (leaf 139103053766869)) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 139103053717709) (leaf 9298167940976811344028))) (.fork (.fork (leaf 9298154428528259072156) (leaf 9298167940976408625308)) (.fork (leaf 1826911) (leaf 69825498701915))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 69825498701911) (.fork (leaf 69825498701855) (leaf 69825364451359))) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025195735)))) (.fork (.fork (leaf 123710025195679) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 140202699579551) (leaf 9371954918371161194702)) (.fork (leaf 8265145767599913156766) (leaf 9371954918370892693662))))) (.fork (.fork (.fork (leaf 9371950412022486253726) (.fork (leaf 1843297) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)))) (.fork (.fork (leaf 9445746397716005126304) (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072))) (.fork (.fork (leaf 63228831637603) (leaf 63229100073059)) (.fork (leaf 133606166798563) (leaf 133606435234019))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133606032564387) (.fork (leaf 133606435250403) (leaf 57731139264581))) (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598382910851810972958756) (leaf 107598678076771388835266596)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 128108474425541) (leaf 130307497681093))) (.fork (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092)) (.fork (leaf 8707908163813707907236) (leaf 9003056068993060733092))))) (.fork (.fork (.fork (leaf 9003074083391570215076) (.fork (leaf 9003074085041038983332) (leaf 1892455))) (.fork (.fork (leaf 61029942616135) (leaf 108203214782563847118798886)) (.fork (leaf 131407277777095) (leaf 135805324288199)))) (.fork (.fork (leaf 128108608413863) (.fork (leaf 131407143526599) (leaf 135805726941383))) (.fork (.fork (leaf 131407143297191) (leaf 9076870068535266394278)) (.fork (leaf 1908841) (leaf 62129454243941))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341))) (.fork (leaf 66527500738633) (.fork (leaf 66528037642313) (leaf 108807456308923179341512744)))) (.fork (.fork (leaf 132506789404901) (.fork (leaf 136904835916005) (leaf 136905372803303))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))))) (.fork (.fork (.fork (leaf 9150634525732254580904) (.fork (leaf 109412288176133265261609002) (leaf 131407546245323))) (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (leaf 138004481532075)))) (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 68726792478821)) (.fork (leaf 59930565189677) (leaf 68726792478765))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))) (.fork (leaf 68726792429645) (.fork (leaf 68726792429613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 132507057873125) (leaf 139104396091627))) (.fork (.fork (leaf 139104127639781) (leaf 139104396091621)) (.fork (leaf 132507057823949) (leaf 139104396091597))))) (.fork (.fork (.fork (leaf 139104127590605) (.fork (leaf 9298240007368016167084) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 9298240007367613317292) (leaf 1957999)))) (.fork (.fork (leaf 69826572574827) (.fork (leaf 69826572574823) (leaf 69826572574767))) (.fork (.fork (leaf 69826438324271) (leaf 69826438291503)) (.fork (leaf 132507192090855) (leaf 132507192090799))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058031) (leaf 140203907735727))) (.fork (leaf 140203773485231) (.fork (leaf 8855513644349823500462) (leaf 9372022478413690945710)))) (.fork (.fork (leaf 1974385) (.fork (leaf 62129856716849) (leaf 111225898279995991999184944))) (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)) (.fork (leaf 132507192107185) (leaf 132507057856689))))) (.fork (.fork (.fork (leaf 9445818464107210014928) (.fork (leaf 8892402629997261095088) (leaf 9445818464106941382832))) (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242)))) (.fork (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679267))) (.fork (.fork (leaf 7852679251) (leaf 7852679219)) (.fork (leaf 8255365235) (leaf 7986896995))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 7986896979) (.fork (leaf 7986896947) (leaf 8255332451))) (.fork (leaf 8255332435) (.fork (leaf 8255332403) (leaf 7718330451)))) (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))))) (.fork (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747)))) (.fork (.fork (leaf 16309313715) (.fork (leaf 75566940623010503428030642) (leaf 68727597867123))) (.fork (.fork (leaf 66528306159701) (leaf 66528306159669)) (.fork (leaf 68727329415269) (leaf 68727329415253))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 68727329415221) (.fork (leaf 64329148571733) (leaf 64329148571701))) (.fork (leaf 64329148440629) (.fork (leaf 139104933028083) (leaf 136905641320677)))) (.fork (.fork (leaf 136905641320661) (.fork (leaf 136905641320629) (leaf 139104664576229))) (.fork (.fork (leaf 139104664576213) (leaf 139104664576181)) (.fork (leaf 134706483732693) (leaf 134706483732661))))) (.fork (.fork (.fork (leaf 134706483601589) (.fork (leaf 2023543) (leaf 69827109511283))) (.fork (.fork (leaf 66528440377447) (leaf 66528440377431)) (.fork (leaf 69826975260775) (leaf 69826975260759)))) (.fork (.fork (leaf 140204444672243) (.fork (leaf 136905775538407) (leaf 136905775538391))) (.fork (.fork (leaf 136905775538359) (leaf 140204310421735)) (.fork (leaf 140204310421719) (leaf 140204310421687))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (.fork (leaf 136905641238745) (leaf 9445854497302812360920)) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816))))) (.fork (.fork (.fork (leaf 9187586568371679461560) (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672))) (.fork (.fork (leaf 2056315) (leaf 69827377979507)) (.fork (leaf 68727732068459) (leaf 68727732068443)))) (.fork (.fork (leaf 69827243696219) (.fork (leaf 139105067229419) (leaf 139105067229403))) (.fork (.fork (leaf 139105067229371) (leaf 140204578857195)) (.fork (leaf 140204578857179) (leaf 140204578857147))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 138005018665147) (.fork (leaf 138005018534075) (leaf 2072701))) (.fork (leaf 114852675792889672658419772) (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)))) (.fork (.fork (leaf 114852565098911132447113276) (.fork (leaf 114852675792886373586534460) (leaf 9445872513900345131228))) (.fork (.fork (leaf 9445872513900345131196) (leaf 9445872513900345000124)) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (.fork (leaf 2089087) (leaf 115457138711704186634747998))) (.fork (leaf 115457138711704186634747966) (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230))) (.fork (.fork (leaf 9445881521099197104318) (leaf 9445881518900173848766)) (.fork (leaf 70927023841401) (leaf 70927023841393))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023841377) (.fork (leaf 70927023808625) (leaf 70927023808609))) (.fork (leaf 70927023743073) (.fork (leaf 70926889590897) (leaf 70926889590881)))) (.fork (.fork (leaf 70926889525345) (.fork (leaf 70926621089889) (leaf 3187075))) (.fork (.fork (leaf 3195139) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3326211))))) (.fork (.fork (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))) (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3178761)))) (.fork (.fork (leaf 3211529) (.fork (leaf 3326217) (leaf 3408145))) (.fork (.fork (leaf 3457297) (leaf 3211543)) (.fork (leaf 3408153) (leaf 3424537))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3522841) (.fork (leaf 3244315) (leaf 3391773))) (.fork (leaf 3440925) (.fork (leaf 3490077) (leaf 3522845)))) (.fork (.fork (leaf 3522847) (.fork (leaf 3440941) (leaf 3457325))) (.fork (.fork (leaf 3457327) (leaf 3391797)) (.fork (leaf 3424565) (leaf 3473717))))) (.fork (.fork (.fork (leaf 3506485) (.fork (leaf 3522869) (leaf 3178809))) (.fork (.fork (leaf 3309881) (leaf 3350935)) (.fork (leaf 3547567) (leaf 3178821)))) (.fork (.fork (leaf 3227973) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3293511) (leaf 3342663))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162443) (.fork (leaf 3195211) (leaf 3244363))) (.fork (leaf 3260747) (.fork (leaf 3342667) (leaf 3391829)))) (.fork (.fork (leaf 3424597) (.fork (leaf 3490133) (leaf 3539285))) (.fork (.fork (leaf 3359067) (leaf 3244383)) (.fork (leaf 3277151) (leaf 3318163))))) (.fork (.fork (.fork (leaf 3408225) (.fork (leaf 3490145) (leaf 3514795))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3408231)))) (.fork (.fork (leaf 3309929) (.fork (leaf 3359083) (leaf 3457387))) (.fork (.fork (leaf 3285391) (leaf 3408241)) (.fork (leaf 3457393) (leaf 3482023))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785)))) (.fork (.fork (leaf 3506553) (.fork (leaf 3539321) (leaf 3187075))) (.fork (.fork (leaf 3219847) (leaf 3375485)) (.fork (leaf 3391869) (leaf 3416479))))) (.fork (.fork (.fork (leaf 3441021) (.fork (leaf 3473789) (leaf 3506557))) (.fork (.fork (leaf 3539325) (leaf 3359103)) (.fork (leaf 3383707) (leaf 3408255)))) (.fork (.fork (leaf 3441023) (.fork (leaf 3473791) (leaf 3539327))) (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 10200743943) (leaf 10201653272))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 10470088732) (.fork (leaf 11274616839) (leaf 11275395112))) (.fork (leaf 14227767303) (.fork (leaf 14228185172) (leaf 15033171975)))) (.fork (.fork (leaf 15033491552) (.fork (leaf 16107233392) (leaf 16643981319))) (.fork (.fork (leaf 16644104312) (leaf 16912539772)) (.fork (leaf 17046757502) (leaf 10200743947))))) (.fork (.fork (.fork (leaf 10201686040) (.fork (leaf 10470121500) (leaf 11274616843))) (.fork (.fork (leaf 11275427880) (leaf 14227767307)) (.fork (leaf 14228217940) (leaf 15033524320)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 16912572540)) (.fork (leaf 17046790270) (leaf 85771570872336))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 116557896908816) (leaf 125353990062096))) (.fork (leaf 131951059927056) (.fork (leaf 136349106503696) (leaf 139647641436176)))) (.fork (.fork (leaf 85772107743256) (.fork (leaf 92369177608216) (leaf 10201194520))) (.fork (.fork (leaf 116558433779736) (leaf 123155503644696)) (.fork (leaf 125354526933016) (leaf 131951596797976))))) (.fork (.fork (.fork (leaf 136349643374616) (.fork (leaf 92369446043676) (leaf 116558702215196))) (.fork (.fork (leaf 123155772080156) (leaf 131951865233436)) (.fork (leaf 136349911810076) (leaf 138548935098396)))) (.fork (.fork (leaf 139648446742556) (.fork (leaf 92369580261406) (leaf 131951999451166))) (.fork (.fork (leaf 136350046027806) (leaf 95668786282536)) (.fork (leaf 11274936360) (leaf 13892911144))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 116559507521576) (.fork (leaf 123156577386536) (leaf 125355600674856))) (.fork (leaf 131952670539816) (.fork (leaf 136350717116456) (leaf 138549740404776)))) (.fork (.fork (leaf 139649252048936) (.fork (leaf 136351119769646) (leaf 14227767375))) (.fork (.fork (leaf 15033172047) (leaf 16107044943)) (.fork (leaf 16643981391) (leaf 123159530176596))))) (.fork (.fork (.fork (leaf 131955623329876) (.fork (leaf 136353669906516) (leaf 139652204838996))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (leaf 139653010145376)))) (.fork (.fork (leaf 131956697071716) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (leaf 139654620758136))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 8] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [1, 16] (by decide)),(m.upC 0 1 [2, 8] (by decide))⟩,⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.sepC 1 (by decide)),⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 3, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 9] (by decide)),⟨(m.upC 1 1 [0, 3, 17] (by decide)),(m.upC 1 1 [0, 3, 33] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 5, 9] (by decide)),(m.upC 1 1 [0, 5, 17] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [3, 0, 34] (by decide)),(m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)),⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩,⟨⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),(m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 1 [5, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [6, 0, 36] (by decide)),(m.upC 4 1 [0, 12, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 20, 36] (by decide)),⟨(m.sepC 5 (by decide)),(m.upC 5 0 [7, 13, 21] (by decide))⟩⟩,⟨⟨(m.upC 5 0 [1, 13, 21] (by decide)),(m.upC 5 0 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)),(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.sepC 6 (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.upC 6 1 [7, 14, 22] (by decide))⟩⟩,⟨(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)),⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)),⟨(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 8 1 [9, 10, 0] (by decide)),⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [12, 0, 24] (by decide)),(m.upC 8 1 [12, 0, 40] (by decide))⟩,⟨(m.sepC 9 (by decide)),(m.upC 9 0 [8, 11, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [8, 13, 25] (by decide)),⟨(m.upC 9 0 [11, 13, 25] (by decide)),(m.upC 9 0 [11, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [13, 25, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [8, 11, 41] (by decide)),⟨(m.upC 9 1 [8, 25, 41] (by decide)),(m.upC 9 1 [11, 1, 41] (by decide))⟩⟩,⟨(m.upC 9 1 [1, 25, 41] (by decide)),⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)),(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)),⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩,⟨⟨(m.sepC 11 (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩,⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 9, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 15, 43] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩,⟨(m.upC 11 1 [15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),⟨(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)),(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩,⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)),⟨(m.sepC 12 (by decide)),(m.upC 12 0 [13, 14, 8] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 0 [13, 14, 44] (by decide)),⟨(m.lowC 12 0 [14, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 28] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.upC 12 1 [8, 28, 44] (by decide))⟩,⟨(m.lowC 12 1 [13, 14, 8, 4, 44] (by decide)),(m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 13 0 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 0 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 12, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),⟨(m.upC 14 1 [15, 12, 10] (by decide)),(m.upC 14 1 [15, 10, 46] (by decide))⟩⟩,⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 13, 11] (by decide)),(m.upC 15 0 [14, 13, 7] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 13, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 7] (by decide)),(m.upC 15 0 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [13, 7, 47] (by decide)),⟨(m.upC 15 1 [14, 11, 31] (by decide)),(m.upC 15 1 [14, 11, 47] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)),(m.upC 15 1 [14, 31, 47] (by decide))⟩,⟨(m.upC 15 1 [11, 7, 31] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [7, 31, 47] (by decide)),(m.upC 16 0 [17, 20, 0] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [17, 18, 0] (by decide)),(m.upC 16 1 [17, 20, 0] (by decide))⟩,⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩⟩⟩,⟨⟨(m.sepC 17 (by decide)),⟨(m.upC 17 0 [16, 21, 25] (by decide)),(m.upC 17 0 [16, 21, 49] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩,⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.upC 17 0 [25, 1, 49] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩,⟨(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide)),⟨(m.sepC 18 (by decide)),(m.upC 18 1 [16, 22, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 26, 50] (by decide)),⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩,⟨⟨(m.sepC 20 (by decide)),(m.upC 20 0 [21, 22, 16] (by decide))⟩,⟨(m.upC 20 0 [21, 22, 52] (by decide)),(m.upC 20 0 [21, 16, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩,⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 23, 5] (by decide)),(m.upC 21 0 [17, 5, 53] (by decide))⟩⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 53] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 6] (by decide))⟩⟩,⟨(m.upC 22 1 [20, 18, 54] (by decide)),⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩,⟨⟨(m.sepC 23 (by decide)),⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 7, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩,⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩⟩⟩,⟨⟨(m.upC 24 1 [25, 8, 56] (by decide)),⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)),⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.sepC 26 (by decide))⟩⟩,⟨⟨(m.upC 26 1 [18, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩,⟨(m.sepC 27 (by decide)),⟨(m.upC 27 0 [25, 11, 59] (by decide)),(m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)),⟨(m.upC 27 1 [26, 25, 11] (by decide)),(m.upC 27 1 [26, 25, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide)),⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide)),(m.upC 29 0 [25, 21, 13] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [25, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 13, 61] (by decide)),(m.upC 29 0 [21, 13, 61] (by decide))⟩⟩,⟨⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.upC 30 1 [31, 28, 26] (by decide))⟩,⟨(m.upC 30 1 [31, 28, 22] (by decide)),(m.upC 30 1 [31, 28, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 62] (by decide)),⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 22, 62] (by decide)),(m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),⟨(m.upC 30 1 [28, 26, 14] (by decide)),(m.upC 30 1 [28, 26, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 14, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.sepC 31 (by decide)),⟨(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))⟩⟩,⟨(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide)),⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩⟩⟩,⟨⟨(m.sepC 33 (by decide)),⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [35, 37, 41] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [35, 41, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 49] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 2] (by decide))⟩⟩,⟨⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩,⟨(m.upC 34 1 [35, 42] (by decide)),(m.upC 34 1 [35, 50] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 1 [42, 50] (by decide)),⟨(m.upC 34 1 [50, 2] (by decide)),(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩,⟨(m.sepC 35 (by decide)),⟨(m.upC 35 0 [34, 33, 43] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 39, 3] (by decide)),(m.upC 35 0 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 51, 3] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 43, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.pinC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.pinC 36 1 (by decide)),⟨(m.upC 36 0 [37, 44] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 44] (by decide)),(m.upC 36 1 [37, 52] (by decide))⟩,⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [44, 52] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 53] (by decide)),⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩⟩,⟨⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [36, 34, 46] (by decide))⟩,⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩,⟨(m.upC 39 1 [37, 47, 7] (by decide)),⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)),⟨(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 42, 56] (by decide))⟩,⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩,⟨⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 42 1 [40, 34, 10] (by decide)),⟨(m.upC 42 1 [46, 34, 58] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩,⟨(m.sepC 43 (by decide)),(m.upC 43 0 [42, 41, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [42, 41, 59] (by decide)),⟨(m.upC 43 0 [42, 41, 11] (by decide)),(m.upC 43 0 [42, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 11] (by decide)),(m.upC 43 0 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [41, 47, 35] (by decide)),(m.upC 43 0 [41, 47, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.upC 43 0 [41, 47, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 11] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),⟨(m.upC 43 0 [47, 35, 11] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.upC 43 1 [42, 41, 47] (by decide)),(m.upC 43 1 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 35, 11] (by decide)),(m.upC 43 1 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),⟨(m.upC 43 1 [35, 59, 11] (by decide)),(m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩,⟨(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 44 1 [45, 40, 36] (by decide)),⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩,⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.upC 44 1 [36, 60, 12] (by decide)),(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩,⟨⟨(m.sepC 45 (by decide)),⟨(m.upC 45 0 [44, 41, 13] (by decide)),(m.upC 45 0 [44, 61, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 41, 13] (by decide))⟩,⟨(m.upC 45 0 [47, 37, 13] (by decide)),(m.upC 45 0 [47, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.upC 45 1 [44, 47, 41] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 61] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 37] (by decide)),(m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)),⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))⟩⟩,⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)),(m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 46 0 [47, 42, 62] (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩,⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 14] (by decide)),(m.upC 46 1 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide)),(m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),⟨(m.sepC 47 (by decide)),(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))⟩⟩,⟨(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 48 0 [49, 50, 56] (by decide)),(m.upC 48 0 [49, 52, 56] (by decide))⟩,⟨(m.upC 48 1 [49, 50, 56] (by decide)),(m.upC 48 1 [49, 52, 56] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.upC 48 1 [49, 56, 16] (by decide)),⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.upC 49 0 [48, 51, 33] (by decide))⟩⟩,⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)),⟨(m.upC 49 1 [48, 51, 33] (by decide)),(m.upC 49 1 [48, 53, 33] (by decide))⟩⟩,⟨⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.sepC 50 (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),(m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),⟨(m.upC 50 1 [48, 54, 34] (by decide)),(m.upC 50 1 [54, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [54, 34, 18] (by decide)),(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))⟩,⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩,⟨(m.upC 51 0 [49, 59, 35] (by decide)),⟨(m.upC 51 0 [55, 59, 35] (by decide)),(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 1 [50, 49, 55] (by decide)),⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩,⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)),⟨(m.lowC 52 0 [53, 54, 48, 60, 20] (by decide)),(m.upC 52 1 [53, 54, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩,⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩,⟨(m.upC 53 0 [52, 49, 21] (by decide)),(m.upC 53 0 [52, 61, 21] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.upC 53 0 [55, 49, 61] (by decide)),⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 21] (by decide))⟩⟩,⟨(m.upC 53 0 [49, 61, 37] (by decide)),⟨(m.upC 53 0 [49, 61, 21] (by decide)),(m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩,⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 61, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),(m.sepC 54 (by decide))⟩⟩⟩,⟨⟨(m.upC 54 0 [55, 52, 62] (by decide)),⟨(m.upC 54 0 [55, 50, 62] (by decide)),(m.upC 54 0 [55, 62, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [52, 62, 22] (by decide)),(m.upC 54 0 [50, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)),⟨(m.upC 54 1 [55, 50, 22] (by decide)),(m.upC 54 1 [55, 62, 22] (by decide))⟩⟩,⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩,⟨⟨(m.sepC 55 (by decide)),⟨(m.upC 55 0 [54, 39, 23] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩,⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.upC 55 1 [54, 53, 23] (by decide)),(m.upC 55 1 [53, 51, 23] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩,⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 48] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 40] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩,⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),⟨(m.upC 56 0 [58, 24] (by decide)),(m.upC 56 0 [60, 48] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 40] (by decide)),⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 61, 49] (by decide)),(m.upC 57 0 [56, 61, 41] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.upC 57 0 [56, 61, 25] (by decide)),⟨(m.upC 57 0 [56, 49, 41] (by decide)),(m.upC 57 0 [56, 49, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 41, 25] (by decide)),⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 1 [56, 59, 41] (by decide)),⟨(m.upC 57 1 [56, 59, 25] (by decide)),(m.upC 57 1 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 41] (by decide)),(m.upC 57 1 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),⟨(m.sepC 58 (by decide)),(m.upC 58 0 [59, 56, 62] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 50] (by decide)),(m.upC 58 0 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 50] (by decide)),(m.upC 58 0 [56, 62, 42] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 62] (by decide)),⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨(m.upC 59 0 [51, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)),⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.sepC 60 (by decide)),(m.upC 60 0 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 52] (by decide)),(m.upC 60 0 [61, 56, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [61, 56, 52] (by decide)),(m.upC 60 1 [61, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [61, 56, 28] (by decide)),(m.upC 60 1 [62, 56, 52] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 44] (by decide)),(m.upC 60 1 [62, 56, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [56, 52, 28] (by decide)),⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩⟩,⟨(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide)),(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),⟨(m.sepC 62 (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))⟩⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 61, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 55] (by decide)),(m.upC 63 0 [62, 59, 47] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 55, 47] (by decide)),⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),⟨(m.upC 63 0 [59, 55, 47] (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩,⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 3 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 3 1 (by decide)),⟨(m.bitC 3 5 (by decide)),(m.bitC 7 1 (by decide))⟩⟩,⟨⟨(m.bitC 7 3 (by decide)),(m.bitC 10 1 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 11 5 (by decide)),⟨(m.bitC 12 2 (by decide)),(m.bitC 13 1 (by decide))⟩⟩,⟨(m.bitC 13 2 (by decide)),⟨(m.bitC 13 4 (by decide)),(m.bitC 13 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 14 5 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩,⟨(m.bitC 25 2 (by decide)),(m.bitC 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 4 (by decide)),⟨(m.bitC 25 5 (by decide)),(m.bitC 27 0 (by decide))⟩⟩,⟨⟨(m.bitC 27 4 (by decide)),(m.conC 5 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.bitC 33 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 33 2 (by decide)),⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 4 (by decide)),(m.bitC 34 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 36 0 (by decide)),⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩⟩,⟨(m.bitC 36 3 (by decide)),⟨(m.bitC 36 5 (by decide)),(m.bitC 41 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 41 2 (by decide)),⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩⟩,⟨⟨(m.bitC 44 0 (by decide)),(m.bitC 46 2 (by decide))⟩,⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 47 1 (by decide)),⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 50 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 52 0 (by decide)),(m.bitC 52 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 55 1 (by decide))⟩,⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩,⟨⟨(m.bitC 59 4 (by decide)),⟨(m.bitC 59 5 (by decide)),(m.conC 0 (by decide))⟩⟩,⟨⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩,⟨(m.bitC 61 1 (by decide)),(m.conC 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 61 2 (by decide)),⟨(m.bitC 61 3 (by decide)),(m.bitC 61 4 (by decide))⟩⟩,⟨⟨(m.bitC 61 5 (by decide)),(m.bitC 62 0 (by decide))⟩,⟨(m.conC 6 (by decide)),(m.bitC 62 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 62 2 (by decide)),⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩,⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.pairC 2 1 13 0 (by decide)),⟨(m.pairC 2 0 19 0 (by decide)),(m.pairC 2 1 19 0 (by decide))⟩⟩,⟨(m.pairC 2 0 41 0 (by decide)),⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 47 0 (by decide)),⟨(m.pairC 2 1 55 0 (by decide)),(m.pairC 2 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 59 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 1 62 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 11 0 (by decide)),⟨(m.pairC 4 1 13 0 (by decide)),(m.pairC 4 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 19 0 (by decide)),(m.pairC 4 0 41 0 (by decide))⟩,⟨(m.pairC 4 1 41 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),⟨(m.pairC 4 1 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 1 61 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 13 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)),⟨(m.pairC 7 0 41 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩⟩,⟨(m.pairC 7 0 55 0 (by decide)),⟨(m.pairC 7 0 59 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 11 0 13 0 (by decide)),⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩,⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 13 0 19 0 (by decide)),(m.pairC 13 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 13 0 47 0 (by decide)),(m.pairC 13 0 55 0 (by decide))⟩,⟨(m.pairC 13 0 59 0 (by decide)),(m.pairC 13 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 13 0 62 0 (by decide)),⟨(m.pairC 14 0 19 0 (by decide)),(m.pairC 14 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 19 0 22 0 (by decide))⟩,⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 47 0 (by decide)),(m.pairC 19 0 49 0 (by decide))⟩⟩,⟨(m.pairC 19 0 55 0 (by decide)),⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 62 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 47 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩,⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 41 0 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 41 0 55 0 (by decide)),⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),(m.pairC 47 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 49 0 55 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),(m.pairC 59 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,39464374277,43759341574,39464439815,43759407112,39464570889,43759538186,43759800331,81369497767949,310099059052558,327691245096975,362875617185808,433244361363473,327692318838802,362876690927635,362878838411284,433247582588949,433251877556246,59379265671192,332092513292313,340888606314522,340889143185435,393666775060508,94567933251614,367281180872735,376077273894944,376077810765857,23356280866,19596021795,23354118180,27649085477,57720213543,62015180840,62015639593,195732667797548,160547220000813,230919187501102,178140479787055,230917037920305,459649822396466,477242008440883,442056560644149,477244156055606,512428528144439,512430675628088,477242006474809,512426378563642,24430153787,398961164933269543421546557,58794086462,63089053759,55033827392,63089512513,63086891074,34536232497912903700548,239718501879877,459650896138310,459650894303303,521223547293768,521227842523209,486039173369930,25503961164,208931102888013,490440443531342,477245765029967,490439906529360,472846644777041,543218612277330,490439904563283,543216462696532,490441517404245,486042933760086,486042931925079,490440978436184,481642737930329,552013629591642,244119770468443,525629111111772,543221297156189,512434432610398,525628574109791,543222907768928,525628572143713,525630184984674,521231599505507,552019000922212,525629646016613,552017925083238,31947657319,33021399144,31410196585,31409672298,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,22281818229,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384217727,67383169152,60941766785,60940718210,302267762492004626020765827,274910391472260,266113223659653,266113222611078,274909317206151,274909316681864,274909315633289,257312835670154,257312834621579,257308539654284,556419732115597,547622564827278,547622564302991,547622563254416,556418657849489,556418657325202,556418656276627,538822176313492,538822175264917,538817880297622,279308438048919,266113761120408,266113760596121,279307900653722,279307900129435,560817778692252,547623101763741,547623101239454,547623100190879,560817239724194,543220758712483,543216463745188,279309511921829,274910928015526,274910927491239,279308974002344,556420268658857,556420268134570,556420267085995,560818315169964,560818314645677,560818313597102,552017925607599,552013630640304,290175846595386507745562802,295012731564574974149791924,3367337155829698736959615799477,251482546378130106297258168,311907879299243541086212282,23909610725211147210939,2416152765,6174249150,36780085440,38390698178,40538181828,44833149126,7248122056,37853958346,38390829260,41612054734,45907022032,129756600832209,116561923903698,116561923379411,402469848453332,411265941475541,398071264022742,411266478346455,402469311058136,402469310533849,411265404080346,391704363136410020340699355,391706724319651455163306204,33650680691584670011613,33650536567599693697246,394124871286943072905269471,33945864629959086248160,191337842970849,200133935993058,472847183614179,481643276636388,468448598135013,226526510551270,235322603573479,508035851194600,516831944216809,503637265715434,2525699939344351588937154498796,101210296558,37635807919851809476848,257527913381994995692802290,111947714803,110876397812,114094936309,4209126706414113260082641113334,473913975381508598435877111,494455678061052546466844921,24339961177119318538449310005235963,2060145022143449308805405741308,2476152119350389026210031046910,113021456639,82956423424,116241895681,301056917940763964056211715,24989077512599129068293972283920644,85080409585215455019622469322819801355,85080409585223917500413821525277937936,278084965896596592349352210,3268312835528038054057002471700,291386101679666085457367318,102286266648,113023684889,297423793991242605182685467,309521760167592166357209372,28042366043830084112670,478750269027835068952154400,102285480227,3773396000105323967912179667236,37783490022612003590439,308304126367774272855937320,113022505257,102285087018,2535609513438380717716632736043,37783417958417406103853,2535592580064073830226040197424,470287788290532664729211186,67797605706495997883648211980384342327,309522645683378482124132665,2416744297419774144189433155898,309521760131563359674536251,233350725533615475407917372,233350725533615477018628413,302266581756288517379789118,309521760077484981921517890,309521760077451992008266051,170161387157184808187556202357419348296,461828407236833154376339787,10304702164991478401066422056653137,111948763474,301056475002715806500065621,2535602251470738833650763174230,10304702166201142054406405964435802,37783526058004213338460,102286004574,3773395998924588214412358717791,37192671763905632932193,111950074210,4129922732009881355041239863651,102284038500,2535534550296548722723844034917,37634727005355653271910,114095001960,305886717522469175008498026,295012731672674566863458667,3723878399419406515654096589164,1881880445346907620353327534445,302259054529800367040696688,2535609513438380752900200042866,34536232493505190302068,309522645665335495506235770,24339961177118580650671964993720699,2436495720376259463441191571836,2466273982050450724810612576637,36749283289814641971584,302259202175839138057359746,308303240906033336071000451,3763492480381408740881655828870,302266581756288516842918279,2535609513438380717717438042504,309522645593277903078920586,33650104160455031427468,29856974740725743986936139547644302,5397395638355251557166957296275062692178432399,4159629665732441675994727584144,301058836456188620449812882,70456386216624323759461067773664432534,23041728506159402222755218484400535,309521760131547963826409880,111946928537,372358007887384040822149531,115170382236,3050356800613450082208637424032,30992789678531565876414272769593761,1938453072505124126963317885601132298506661,30506011840789780536677421177147815,2436528362258832773967503987113,479948568225676996370370987,479958604479581744309408173,400169500385016218778800558,70457359891139638563532955323616924081,116242682290,3773381483992360453135567294899,3060338910847023991884305273268,1938453072505124126963317885607733932200373,30830530399284500837764636974944695,302259497341767518455140792,301058836672297609680687545,3783299521304960605267365433787,114097164732,115168154045,195868859424670205243167166,3723877189608053071699988222399,27585315141253940271372237661835713,2773151319101256880726643184066,3723878398533908688737902825925,28558900489821458297999871284515272,459410555597551108461859273,309522055369566930322854346,3763492480676610742045980365259,102283252172,2436495720376259463445486866893,115169989070,3763492480381408725488492253647,36749337333016075899346,2812779912781391136855169569235,2476177510334501825987165655508,114094019029,113020539350,302259497341767517918794199,305885979634683029876969946,28558900526089675536221329599467995,305886274800611405442912732,2436488466673677744486849548765,372366714822651027402133982,116241764831,5397335743342004957008384139956039195459457504,23041728506159402222755220095013345,163514598081719703039442570109407990244,34831632655246777520614,111949287911,287123632921345234632269049637967237610,189424401348636873194902144500269453808,680645824944624516937202231289189549871609,30830530401702795198825277953577466,489630011036498777707057660,3723878399124258614864468775423]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1505369742894921914635317580566800311409816639576809685065659245568772084807202944085668348428762561026183602258299963543275058139177831596515489122940038079907405127945223795181823026032848114780835770900368168635029976411979117619728914044721963344091568015104927252444581389708840242320091879927051338596190018936026651341676390068366899388798847451028807763778576486283565276105090433196228606455737881594606067462501617521061431852677518616996781843110158809810242532527102331895393349756298467345203138511422260290466093716961991559396403356780424034394228513195215558853816511857398282078976064857631905344436078645691895003606930332101100508214821663986337370538029665584278525353907824824053273954180694651818191214588595116350670770889208384024975555199094777952785933486578031158505410466782607548495017425972946164175286494723648758799355262560107808454618982601496433434598832429235933651948682863835046698542752570556019447356583728579622176679655393115157310532455313839186050647726262555947295520653824751350737859901991037258787264656942170468896302071693572680000356911860394001897348994421355769248535243877550854503994325277700967521025246020761986467684261495525140378839768189652972307026265383864014946028847072902393429528020799591385703146933418451175528343445473690936864274372744241521518528543376656383370010018314215107521031085689825256690284347178422499613782953305469815937483801868367921485279583011232655931490433154078806645122016493822068900711502314442455875491333556761812240966613924211872157649415523862378793116866813728877871673846723712593547265803580051465295764065993488102086869572240631841598522411282090851370785440585071021138863225619304046293994059285078646085925046763060060274450324107252361298084016404399061079735975294993493924150525447717102500123143047964905665909754941789365387108456411077930872909466543448119180940429032109087405075085660251905092577415672816652109268720301373951105893365426669333074706266544020520402506986330381086152254435087414963376491190049999196683441222961455208356327584371865715105921239854263075186716113360936160032029630713703897555819606781090198869288428898389393552330935420229388947141772438883310968992234728395412576624474689540567043901457085585682967383359628444360607840177610543697445084838335998084215188361123812527992117670995424684600228829343827110067049278175839761320644409175095482688248534397510263666451306579275417809896369793979850520376138765923722160992318462566733127163930498430801957479788593053704371019565453194127007468659587449559307058126527386046206257176105295554704150290447958185990050444185839448896753054703948444036306481347810643778589063191096695967649910458274466331271208312307774509971216468878286508463141699931445621596685977883208806286313879915653964599070745848082498504566306553363930717403475565640064122177591152852878523761131246908476074820523992819310246120438259872154877004902136027906318147641984928635638675374247772344485643425821046669018852469509851761329884772370881859297440204286751417861128457827047555807658860518072815879229327010377094045541028928834603239050027358958914785453551675771195357867220104100594229090418742740094739281994187873740645105889758672755377440278102812938103602428759083013196143250895251626003212639237693823847764166405800455971983303688114034618546921643272750469991832331178779236880105368907090039901743748870269302043905786492289368601714995279719596145181764221142914515260898152592517816836219357130280405680695988150969110133885556302209708385236741249794166944725015170134202347783635305296929692780748829359779998919651909044814378890692217868218356763184923130398005130229473888630518972953151219777847410412623428662587625184081251764865514531587163168417677799253805649419279530090434285962242103049735871689392590323483350061835968422068009613168400774494570242446003513109832270521328459751619801166982171007093385720033607389199470922807849749501338185947259236206263016724828572067700238520571004132298066261423608741877715137497648603949868634833364359495892205599371783445964838106339008464505731390376692748737599921529944881140901947137356136020699512028279159666473492125200657580048376987278253572939395123718897537679360211975812287930734172393460865269798392362592181282932224892299920822645172014734883220510943837617954653860790274)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2228553225847625515833628430849,454574999821002989960434179,696981374102783361978372380764608531010055,114096771593,2436495720376259463439580762634,19959772940113096557003625862894092,302267467254038449236808206,36601258895891119215120,23909718829193849737746,166172485690399667443894345174160052757,33059484033738884518423,3773371812585659403318149386781,2476113429001218344082526769694,23041728536384761322409794609123871,23909772878986988360224,32321614270791040504354,304684727102000548824912421,37191554706249824997927,3773395996563116707419159269928,3763492480676610709047746138665,37486702611429177889323,470287197922664710911758893,459410703171527897864081967,10304702164986902995967419068748337,680637185043761743939122031412482794525234,2466254643221563339705142219318,28558900523671824005096054224491063,2515763782460643896209788113465,2515764992124333273787344884282,2515783127635229215284381618747,2377133843235266624495679705660,308312538371269263399064125,278084522940468074709783102,2218658173032152630233998299711,2466258271770738309985568297536,2515764992124405432539136922177,2218641246004390487587191788098,2278072040624234737382498505283,2466254643222374020623417741893,3763492480381408751883483222599,30108185147923100734024,32173968282603196322377,33945143970446965805642,34535439789602838221387,29517817271173190390348,31583672463447323906637,29517817253581004345934,25385530408289024741967,31436639013189729227344,340930363831959589640278609,336094070185633119124132434,319167042423477278177628755,319167042423459685991584340,423138205676134613663027797,297422908529495076428681815,1257898213499503969488221246041,3723878398533908715125376586330,3763492480381408787059264885339,35049271596843900279592537636475484,10385831787687244639828752843969123,493256788495342665231176292,493257378863210619048628837,4120007120223468589941995541094,4090301392622498481251604566632,4090301394983969988251246465642,4209143638755366494641562391148,113023029869,475112864947218479671546479,475123491568991181428036209,106579530354,484794898125908214825685620,109798789749,282920816586794547641848439,282920816586794543883752056,282920816586794551936815737,282920816586794546031235706,282920816586794546568106619,282920816586801150348759676,2377127796244516922344565117566,30255578934535570723457,34682797512225863111298,25680894517037350785669,24795270626727871910536,20284796639806441709928712057918092,24795342688717003559571,2099749430075310915933848212120,2060145022143449308805405610649,2416735833167861145145346495130,2416739461273719756116578144927,2317670402008789161868189242017,37192960029468036305571,302267467019816075650634405,2416735833167915194939288752806,2436525944407211570107343934120,264782796933714012697236138,20690543879171728120658977415762605,411048357058066173695496880,277154422952952319775224271699651990196,250569863037254002317148130494045098677,37191446432920582394551,277153854956322717085961296525457658557,85080409565402373451361176314947867335,2535573237251068093547565322953,279811905220486822755186768686405522123,3763492480676610673863373525709,277153449228916991009379161167478526672,291384330143556117121471187,1248192556024252897748193200871352530198125431272706786,10304702164988673919436088834691812,304682365432396758633714405,460609592719251970575700710,203121971115918910366683881,2535534550296548722721964987114,279289906678997778227237614,299846662153940440689709807,392916535835196397548016368,23041728506159402222755218484007665,3921925832277013384419533460211,82955899636,61149356139072222536005628373580255990,34535493832798366831351,1393960089181281404404442694273572690825979,71783180105351551290357731702549910269,275659880251032605258060542,37783490024808610927362,299847992103104139846980355,2535573237251068082550569997060,309522350535433726526886661,305890702469599640033039110,95841587975,2228553227175809090344280789769,37783526057994817868554,3050424501049698372588841571084,22717170333585195676965467746669325,1125473186273193690495435806302118689965776031868654364,2069121502376488532258625379062502541660959,4107742508908417824,85080896432399607344587011642351162147,295012731672674566862410534,2436538037945628872629344211751,696981374102783328122250460749541778821935,295010370201160965587342128,75529227005228871135702049142757231277619619600500240580481842,309522645467177112707240755,276876482852898336196399924,1361255759516408360197053730528824851632954,15172906370813698856760166757700414,298634195532335740548813632,297428959638095568348844867,309522645611320887280112452,29518339723916216668997,914746799889189085788320324952080806712135,276876482834883922386096970,10527198652596599713240251831674466055776113485,28042438110221288936271,696981373615926269470915442552304879702869,10142403264407387126731452154549078,33208084954392925541208,3763492480381156550297638572889,10385811996363685016678019982037851,85080734113695610434880810926968804190,85080734133492979066594167933251490660,2416720116099134423836301366117,259947093583189105867264871,2436561009897618968197820126057,309518217906306064357266283,30992789678531565876414268742538092,29856974740725743986936139279143789,24339961226686310250395827815453551,31288488311733822854001,304684728399065841694839667,2228552018249989541686609056629,35421784130496021435255,2535573241236033231802486788984,34093618750726335107966,305895130084535885419647872,309522645232919560387007364,3892234614885201898028365321094,170161387157184803759653009348942369673,3793161928547610526922280997771,85080734143402544010713867017989526416,461828407020607583086941073,3763492480676610735434146157458,3050424501049698372593137062804,4050661917871631396599383659414,3050424501049698372587767829399,18243686561005654557808087485114705637470835612,80427868191265314913304215336900891553,3423140386208715686,309521759915285021760066472,23041728536384761700718761183351721,3763488853161210035830299431851,2278081712621087464774601806764,2466267943767591037377671599022,15659902110184457077041474588218298,309521759573011450078991291,455773889440793453876876220,17525824341162468728607610947965887,309521759789204022328333249,261155133526676654541411267,222466703393909317098968005,2386999880797222384549306307527,233349840089919731243094984,20365421138231644363140675460993994,1393966071437894677935985379602509270881232,2227012519653604516969650643044061765899217,2822654423304230979103673422802,299849025120701881922098131,295009779797257610433041365,24989127097901136677734560738087894,270830820106540948193809368,3773352469772257303688146195417,24352620850743750104026,19797493857452180447155474391045085,28485195987994196284382,309522645683402684265075679,3050435381382074904257051628512,369472147035107,170161711735163211439886776132865102822,305895129976429699126924263,1663987281658921707677504771049,1663987281806495655844438217706,2416735833167915194939288622059,20528215254729396253992505972134892,2535607094700991517154474824685,20771713134087214659384079620969457,3050387024349290319090063152115,36306507388855183971317,1393962083753946968700809828744530660430840,23041778062448813709110373809427449,23041728506159402168703226862932987,2436557382677474330519436203004,256314705953921914972574717,155537363828188413600471696454991483903]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 36130233145047059707409550940934800821830638385740366229739604801315143904547335261138943584471697326308712018628100613879684582202268310408609139791425020089216674121267738029188596253095007309206719946260489526515768333550426073923317530081238886842598948969754171588496688686489183573715091756945378621065181030318647868130099845065428476915373858728435293625401758042196572144478657804616514746324498598331051101612763314110765395290387448718559642592407018639257348148980160562674420360915580187681922194442156290720679175721423267041414972390418571744243074500243868830149069870898812798847651419553109980046855746647399150593725651677852726301173695448200865165584945774676505972616742313853219295260855016726793874615363397737791908018392548658645224952877560618400863651694304955994735721152877735800346955209872328402612619274633858070561096501809016086272374334225503822374928026940358128850131938813131522418753907346176298167654049083625594864834518653033185460153889546204486197750344626675479633563596863664373915243536848358951845739895365192059015424992771229823530678930460849494753103072454066407838623241440742310284290228576644969616763152250129992493455280228610436732103654364721536765635569553718865374280099635807602976953943682109410119513610715491139032161110780374745963032259796515160422119180292696236908348412573457437687547558853259851722190744980203181080144637986781994145794799984674548125089861058064479756750493128811001659176418916405358265627319363825303335210709375639310526686735441489870947804593119595462006999863847413045226489756791156433527191732579480331780910341549980882832197570404346388260764064692069357539860115311722549374827158075890820670202342303672287836558534554272487946730497727207631917930932424828089763853738449244267090684235358722729737579682584993069306822882044728880476894454820342392587819557098668278417125209891094010932505870146218376742431927277963343604205964194967345153490365601382496121311928770223252166208044362009608191985819731320959999329559456782399414705938718076259004342829086146383009994698763668760823199539988589797004544555715379065745873771063822878893761469280339229384448615930332733122955149613977152286625330149949114918312241507684757151860782949263367333967524483853901745730681304080715345358959172152126126282835715181676838264220290344007691390342686608333332881359170904465073375116774305700591465425173833995859674017812341310018520568890368485815255462337214398001934684918707093793269030103657460597369810312950101589200265745186645316227890396537167588970048560664965530966700519661435173247897319974956484938198159479370521981556913602811816437665325904754379533167209453799235405847698553600278374763700991470314144833062213350853671871347668569385406979558027904938001076467717330922410994111306898943691835738742231809809607881377939284553183891195893455537973116172196450162671569825905254214782860418118907934304142266436267637898580593646429466930743625096958096871642674219860149029483146664935137653441310259379327737776126085841004284700621272034721243734708130209869677673935257396515874035970306226175529755019296827452845633586000935819704868851002252827517211573674274173671763222925755636556493337576136656556934162193466544518193881390967200899404218372754429660679666437741000513424589872588298640233059151292165212733470975946171358076419319749043417438934630932917142721043711933243711982950364397223324082345888430802717444160232209054628681225067896440148492640069747066189864309747938711665781290810070211277009168526056955993422861364867117495577712015193336215075869371328226480144309628582461954422945492154244801364801849319125053291289466921870822515569132281506448061661727454900876194119549874452623382611413784893562156839054955994689036584510633842923522801606765758309807071434274569168439132960861641401312626008915986)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [297423794045288006176936960,302264220284781517201019906,238184952586128548187149316,20203587744205210467511671060599814,2099763938661282206735015777288,2535607094700991528149591102473,2476144861367676229619079418890,2416744297419774144188357186571,31288416254140858668044,302267762492004611255800847,35049241881443712377145271124759568,615300976753017211059428764651775691265042,493671858133208324219337674613453370904007656660679965088390714391,295010370201167567222084632,17687925161664587275744380991050778,170161387157173927707209366148486534173,309521760131528181208060958,3723878398533872664338930373664,309522350427347328759075873,3367337155682124784364033807395,2505882025615091074130676814885,27585225986602111447124855753577511,307088411101201899805119528,149555675508627120747522684244203803691,2525695103493445145635467236396,33832128924828120125821589575046189,256315298033368850871620658,33060384775652712027191,13630789516704225927292148277974073,2436499348039234091454317663290,2377133843234203761789212300348,299838398426777032959726659,1344924199989635438679631536294783751492679,303468127941406178756695114,4090301392622498481252409873483,3208861485036234814373688153165,3783299521305122776650427077760,411053226980487224038823043,3763488852275532122114085491856,24339961177119318538453712347698493,31560548568029630741587867428132213,421299791304283645894175447787011804303489932872610086996222940576,279812878904870586479869875017007011260,85080734133492976262689068722957358529,421299791304283645894175447787011804303489932872483986206656566767,3723878398533818590357076350449,251485055405562098671293941,299847696757071375026099702,15543241092695471528526892427295473941000938154354866960532714231352660767718331651583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 29296412922615847945747208324598123224575633569236608974733716262694486530352536144439117931549752888484561410600175082873008093833964478438857229599184639960118420352684265915128068501547836736590379404065911453826118394338850367841136113159375405397753025465631949309579778687853662631057097709743187393129390851910996419378683133849977532147227396620971071588565968547640365498242511622589476409342329022028468339010355965507702896889250565693649929413803445188318256792941939832041117931467036284147377986510908277481260539399831253919141779992450449983755206591252493390156295089042550794835556571056052233556121250287303263450383901664724919976784862393428192678482591776710225702768685136757227424234222301600986983848734094884873231945189737965297094762294724725436669439993834002880793368260394736023745589156053228011077994919280614134371856869887079435952088460254873603802565333659648823672537379942094747405128835622946025864811973480561116753925242303817558602558307169919301016059254330025046251234235578114942918072027005619137884589854955627304503758626107564693509296417535232562218975977265796922115563755094213504868037379945712940721055238987144678842441032158540786094374744970994044269504771183226354247769481822902144411981246153809317190989822343232458831948950173942858126482699930324384579306933942142674218163292129722458894725687195504252254717150272746868346601214613816298248881298435121472227602577237592652340521917470907962540493314547671947549619866099664003707221232064285534869575593861731994097867825304332298044841546665356621001456417201604791960614190377653906263143100947755939890624457805108297320405011784113843515937697167225293820959323306641650518779779990760161384698240430023916019121425716101160208632533644791758737829594234481924740370224954572066546798269314315205001801184244067552719770191353546689082583372855309069123948400959726102542415006552292605268018110548605411155098182186429918593964452890688925727127787223874605119127876769026464039574380223380895893920439383499402000001952693530161192176805338179771993968917619797448439943914346999800051272890340660799789487866386219255816845639739493051114843009578118772567146435013801977245828325518548699414950297258677280268786293705655822467081065312352632168228960415220998033611939710081423405152182836457402532747332348226117819097289714286272033455349470509456091681102782424770313947739354119460917645312199498194595038163690298009859766270211051549292831747314011200484174181139048031254199381053944912959509110282695918959700803400296629235157331837472180230580837304675251687387673171234443372576873301803998782609842729817088054677620621956628645374586584618459565058283548264436672086375543631644431872508247273377694276164804082654191966584374458656470100256328558309344767074156263991097463775886466565343055913111609539083928901439640860482246513250117022444355249391264468441319357219685881433070719639204609164077421141856905347124301578)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [51428197180698687242941338841187964392515860946216199304517215,32616690140372225660527,37192960029470452225649,35422018535405181605491,3050406367162404153155515979380,309522350157142350796527232,33945143977044304172673,170161873895337137517181594064947254944,326708294928299440483630191592222973531837,4017553956854798016,170161873429871682745860563315797006018,680645826161727554313344410589044968658629,3549205980934084294,35421856179289668884169,37783417916627104863946,37783417958408547636939,37340443892473248224972,2387032527107626828292907341519,37634745028553745962705,19960278086147424687330798748309202,276876482798848542256010963,459410555597586292834473684,1911609144309626105837728667349,272040041290279719398938326,372357417537512892522469079,309522645611327484350404312,297424236767143568129857241,20771653702080126085675614175762143,264782796915679820830971616,2971186666095715317053902722785,1238086335987229865071686883042,170161387157184804202645116086062946019,1911606726310196707220949702376,3050430545678742395942117086953,162181069680248262223097674804340463338,10304702164991478743359784409110251,10385831800987052239343518724265708,164175317381547294760697209019552700141,10385831803401509677656611004126958,10142205168611741242949953351456495,1328590646215161207247715620122427906004720,233350430457805281005213440,23041728506159402204740819974919937,305886274800611405442389763,6866412216730419910959883594036433905282833476157209450247,276876482852902735050086155,309522350283243140362934028,372373503224470152516605709,680645826161727545850863673286640745715470,11419359170842271994150201006718134754286507791,1393964742534457030535913208827897305110288,2505892904176598281485359748882,2535607095586705494857716995859,28485195987986680092436,2535602251470612715264715298581,696982703574088819461061451322748981090070,430393531643407235837728536,309522350085058363916130074,309521760131528175302448924,307102431437616368896448291,1328615239042711351138387875717699641546534,308304569071606643158718248,37340209683300512241461,37783489987422799664952,36602663981590121453370,3763488851832612035582506211132,64474454409112587928727811650118031166,295005647258153567937763135,37634727007558166058816,291385954105731089848112963,2535592580064181927614629779268,2535592584787088904016773519173,165508845664166816708965218421824558919,304684285785520993186748232,299847992103141523242325833,151133585647605209121986387,309521760167611957567559509,3763488853161210035821708482390,309522350535468915193943895,37783490024800017880920,2535573237251032062551523104601,165507790830266260795410344107178202973,28558900518836120726630940724336479,3367314186239072009213235205984,309521759915375181712627554,301050571432061099081242467,3723878398533872686337485444966,295010370147117773816502120,9219996070721983798225603072662782355120187185826428491625,305892768649057673128712042,297424236767143569740568428,233349692191672781339006831,1339503611224640976504080513083081382500209,20365847024664450276893813787334516,2436495720228649482054496196469,914746799889189085788320324952079732971382,1248207171085238592191703935065703385700261293755406199,3892286588954501474704605452152,4040839403409636916887861598073,3921997159638240410497545672570,3971514761209655621493510641531,3852672517438259115103194716028,4050742913983030149891693352830,18243686595566799392792119281109381603924318080,31885611839484597423848291916748673,914749458669699214114196137807873013061506,33183686025096262285889276093863811,1053652073079071069447459431092361664375051979073984388,914749459643373729428114477731924622382981,4044268465329162778326707144795460484149817954741842637284587889366918,7493731023891333137299940461641261956857010055,8729597493259814566846852614500065452081277206143046915976,295009779797226828402890634,28558900526089675608294316799989644,7493741914255329007830958923515170754182453134,430406665797251917004543887,33102090922442304257551995165153168,271840755442217187708635586353485256594,3723877189608089100496201881491,10304583293723303614053386203895702,23041728536384761700718761182893975,297429254335577019732662168,2416724952245188803124070225817,4040782583748739252703300097947,32210130306090624194549959415240605,23041778053986333115929757148321694,17201295905743802140002026839480223,29856974723800339790458168908748704,37192960000856573122466,2812779920013091336075074246563,9024387426292149115675112204876121785485342576423749031845,1393966071681323180664251965608642059966378,297428959638095574791591851,10225313145530185322490860937498523927315396635496590546876,7552640922260075153513903722148384711084315606408388351946,4119731183410049236707577899337038049552083085648248117210,17530454754501486572843686926658992231437735903,261206932189061450054485971530370947040,299838398426777032959727585,1034570063735885040519894489866705799747558,15659882301934312215355111972313069,502931884887518183662229488,2535573237251068084749593450481,30830530399284500387288126004828146,15416453767772203485967539201742838,10304702135968403554446448228341753,2307781390870665064049204205562,1252388663348096800523136052688968752568316,2228535091960331296396007839741,1663990909469398235086463440894,1257898209957026416042617640959]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 129045347251389351341499289837207824754156408140134258819908442644979224851944173194058895172401331556587552933446079378479020308190743407434654040591283742473102855559319596065403901102168920153847027274135006805823255416148827214387736849530428551978082581783595640676746140432743818996004742780789701562460276878157735022312207642568571542615835755643903510708521037712478380641993137673491561151904348108555200009027832847889801142171549654919938377394058014392804305262466752090841272530568865131869879182314297416147507178521856270056315527351654127666650012276598659438360160195447046006767383606038983654507529800946326595028142948555376087178187257147586121227071676633742584908043055911370035008745716883555136716856688000501582777750005282250910714964145332151250261675100388259113250945532868094672939610339088053957560165786188507099292371468225557691196048289893167302438366035852350259995354554522733295607817568302950536200732816013157574086975849264847483944444503962451821984624920593335555784280134253132730662338757520269755972319067838444600378375397758229873684588240066484750867533343532657082842165255902069850667162992386813194926376769643174176660858797701543732332548547118286480675281768957261797896262097066944877970018236463852185960024923739246262867003078805137081406611664177901861855077392522317146809366454177913442892737045982250221882099581614922867609208968785298445157787315131888174395835464261549252269702399162727917240940033109191178701232447202810942011947310255024506636151150410673348098360333739323128015500963680582930299682705573937838496349067625091400609857249761366561616850621895100143579900972373392176857941303014161029541853841691604221989542269079051860119885876905887562557430105661881501141204183659405590276187835446150585344368917205111451064050130339090132935346091156477802231492416886332357364335861083440856667332568577276227735412069563240123864436127842219065709887109766149141655268024304999623647309643534457800465161110707281218975364233611868680195683998491755333914376583303283985779926286314287730946857187259415279476764287655192997887601095529046854325092329676267906976219492241984314066932553627567895782021861645536123356218202125288610632992900067872944497266444749409779803661300460918420082762815280172232968442601225411542773639817211286572305448904020229331080611383658014176822116056121143775906757268322783637255680269042264397179043320593202447484113801606036381696377484564835692273367742908668458284778875871378326534512461578614452125000636432020116156420411118989681951128077978617738164034068667259353936684479217518499295959744550317734803725416044281342177900967962958948100855124422674053600395487123560356848297318026364824463028028480259277134371607403056454346789534587357309808891249829174846767415511017696834121939520897082454403311996338060421936799768485207078781417011718864641138652487692225616342737614351772644075599878973952742232325565157938161594806247576755365521839034589967060423477620524656378483635494095478717717740497216344692633238676691481712997691648872319741800984387594049327470107035098778931880046388314146638741838249490605145094591423934619041135110463172495949473140263053906831760744399491016891838612744343426106003518149383793695717540169352257164504337414481955795661995267302807411223849429973745225986418958398777798643307242581424331342958061174103988847748608362957327684143836317889076463477386702663738599609416191033916356435641168)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [309521760167611957566511104,297423793973223808626890770,10304702164988673883398495185704980,162183666145628870042725544627421124632,2535602251027890870691969636377,2535592584787088897419703752731,233350430385732287898359841,2535602251470738844647759026210,4119731183410093930754780304719981262356803111045466101809,233350430457805281004984370,28485069849815329577011,33208012896797813872692,2535602256193159359715667908661,305891440447448977056438326,454574852247034997724977207,170161873984536521077053061236541102136,1257898213499882300444222691385,20040932295134160737736278786906170,162184477422205975480760238734799280187,1267801733813660833923711408188,1881891329073755308344841181245,85080896432375420562882314982115383358,61388778439314572971385400936145174420943578273855,162181475368061670806605910659476068416,61388778439313906978183655429895133689000350652482,37488107906035926079561,31288488529444641347659,29856974740725743986920746115438669,37488252056408374024272,301051014171944261736044626,36602375751213432477780,7493665687683042392767060768374501249753749589,155536227834967902260213001824129783895,309522350535431527503632472,309522350427358332196886618,9024387426292149115675112204876121785485072290073067559005,217632033277260507711707230,86239034614556544972368269259655990789195521333351,3723878398533872721526152501353,286547594045645037872879722,1546354742773521568086401308362983319967853,180784176036588914836150370941794523250,2535573241235889101223127455859,4044268469145738746082595210345282103541768436844246473942726659414135,259947093583189105867462776,295005647258153567938287743,309521760131525973862291585,6277811183731241987827808592982346002877158721929857997054,307098446670588099741784320,15416493386689754300513593473177859,307090182313070274271418628,296214868243694371239434504,24340010752750362258767647353641227,81756933848534357692519516704634181906,166168672528053819742415013560416147732,6277679483068777155561976290428902710966595754072200190298,83085918475215905487503445102160288094,696981373615975810048128034555024592476512,1938410545323262848902126572510722506496420,3451282952243787416061986516205156251606087284232122700726664554617333,231611678348548058521475815117838714128270165873150287411062982177913291676159]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 7471579213875727574445361143676457435415364768557513047437574950366932322863972705873102619707704227678502802297067923533825479244795070690959704772983320683763696361424520780801335633704733925126990733566498892775508871008831092213691384671456398437986369897312045720468304300324285772892057367912606180221954356171565663721432526634353525230820529911982399608214466498500924774298030651155181925071299693111771754718902402498182488415861848334708821998757830655553140706595492769186086916913746086331431157648526373922994649317410194695448876430018457784091962892666866510341411634163533731281743325891478393910668097399226507798117982215601928482769383202536552999169953688236064430390312273576685889296379208745479574198026688733682729457346541217998868315873468027202953380059277390520392807488520710426992729265205046024586488293529874435133631618581639078839584313981926109998070566854920460610249724453369137912588315266106104840087344915081394090785622376624525747319318698745099065654402403879090119352465900929015951927122628590322528566978629114254009016449969270091481860798294170461173310169107233833438228610110539391385526071822035316129770245408339925919515112609766473184634347642605415430005447121429848531500176326697442760974597570405191262321950549832266173126489452323511957857767445564224610805930132633789690890010143081774830674320025861068471156923362905502426479768226433338677375833245613270039836038163944483542183790496235057343570765741391961324321353399390017017604407416225509348288714330083528496054111084668087655916636020223515216125535681356825528700967372097373299045834671805128229995618884610077565218629119656763827410709131046482364354987291770362596583271559663333374957969478711421488089829022918744702289903946727397714318616527705167629597776241565046783186293695048082318999997998914567607871519717138123619536770591717075494279014353228292692135606115627720462501120156127490120200830579177991552740345788403712041568208022095320589402600272597961734165553476367396445870565136809721956248959509300590877507990755279585333072334103465988008488695002115411592065699550226683555494777413798251914503414931040273746637119440090929236433959724911323902157045332412497765146148529389573290790951966280343771320603665443085953672167128401195970538965207917203293988636409331275460529648033818521130072813036112504756249162009530068009679652998563994396900161704428329803059976967309843000437059977630327654658682782475437127568773545406541851374609051745564007719540141765651872915450205167430338690029396726499039939746371213786605117972403422916749058049453554114063856802805591339314437069549305279977189032522433534489346428639708517561204374242175992082033267947109594814005739267229892099171159519659940279974069810914696312887089066206137348333185598796678033917823030526803157787317046080649677227337231439871093880797183993342004487822928250896897606002452661877307483432990674685773898131254941029173049954747353138340838625615934321895680534422321686499871596659221643292464507725928520372310288909398433112771413106)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2416730996874286876269943757429,11419359170842272023860761949657333345486641789,93544713900518076949745063341092864326572000418448,309522350535479910310222481,2139403409131369572242070608531,23041728506160583048569716004264599,297423793991242609478179492,168167626293144642125332160143993215660,2357267558304716979222925646510,19960278077684647973476277436029627,2971186667128732985183248456382,168167626144567657418396169957696346816,2535592584787088871020418603717,279289906697023172663286471,309522645665370679878851272,170161711735166838512799811759334759114,2505867516734332337680407632587,1881894955851250196423620631245,170161711675680434337676440214787332818,305892915628477941418531540,309521760077513567076326102,295012731564574960190135000,33832327020622881016240913838119641,2535592580064181927607917910746,85080734143383199721572292067951680219,2228553227175809090344280398556,281709381649680333206657758,730413586128587836650795890173612476480102861420894965,696981374102832860234769138482382531107574,170161873380352871805903879921628093175,459410260233473144847768312,369446644587262,290177175950145438522710783,30107896884559181421312,33650104151658129169153,217631442927400348351372034,23024130987472599816964,166172485690399667443894345171471866630,475132640253235043298843402,494475453367069110094142219,3931900672130203148748774349582,86239034614556544972368269259655918724972201384720,15416493386689754300491601089567506,217631442927400352914774803,304684285785520993182587668,1125538955943208975303062141538645805332286817480514333,3763492480381300654498920667934,2535592584786602442682270522151,13630888574881387629948059094620970,13630789516704225927292148277975851,18599736259657719614951596458261444439814609709,493266528664461552213302062,473923715550627485418003247,489639751205617664689183536,493266528736527943417994033,478759418901152393321519922,3892286601499584646455655045940,111665293930341797132789188261496232757,1065624694001442207867047438293464725785982140743293750,914764083017616077932471412492260095073081,2139948090149107247661582876749839974964026,914764083017626002004524628983155258071868,111665456209411159274407334344532433726,60264296369936149508991766129946565752783456688430941399554880,111664320344970261942849468713617595201,111662454066114617965908082420999134019,152215023827184312238058231641702210405,93544713900518076949873819985955425690045549648774,111663752338457693039420126071417150344,30586943388243852857990029369285513,309513494891214673652784010,111663427809993258086332711630660574091,6277856098234408044702727949065415969133129422830914771916,276877220668611490638076877,1312286338945485643501701921198131320724431,11419032458559335565154426234171403062914325457,11419331910365377149735195208567373326078712786,24340129586531653062113214096350163,3050356800613450082207563684821,295012731564574978445974486,309522350427393520863943639,3367323858974046723131675646938,170161387127454904431178875342951816160,11419337386786910343246908871590394868217945069,170161387127408960675096873966268324856,37783454024602115382265,143572851384055723412567124454508993532,6277847120962920305709592362702918348556908176315845450751]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 12363283576663105840384141877195325429984761051379795578068059450860697021473490890939451747596684756172117011997048077288350737913062545991387900510815259054710859824250626464086516382067879474477462054145278551651774304631268627624393888166691984955397099855035541734121208582679853997674272599133160473757003497704194657541326570807925354721785323322567139912460627912274769033887805270860326967558372844918940422777089819880705992407614045948717808403373770632237919083282334894121805831974870898773318232545132386728852976208274217585480135157977114204685143622353791226831270531167562072038924014972119486542076591284915566601617049943319176752590020399945636817324406139698634110453183021196496462027435798821896196618639886226117479340232714560345118568968026327249309821606874461494936243363148850064385507247176414298343349136143911269625520375831978540308830562485316264349255574858480161017936885378496272505986743128124828994840876862937597496151876960094660857573706944098073401603477360048936532891074772694365888768100740694504349091923517529259157996513865758471562190162879051442757724907706790791788448683441851812390241790663204493895339854242436901362525600629580172668354243060713793286756894139068408968985983611337761478861466968077929594938441825114299888480320102624785528739178025411372433093332045605778622772268993095070581177294666514394425356145119380869273263323076028992611258376469419836678523886657757397206450771520398722292332791167448023995415558982715472119907974218625799350948729925812345164345250825960942321578179260640743954551666236306118358897627321397227726820441586040037272715391234264431359208831873572574426979957374466831493890686534995258350861215541944182624438961949402667456510186144086812711143314573244909210927664020675998079617982077718827971836037897256594568739479510404161929231097655380310998385358603126847044728008802802631547804223846609501112667017074421769219540422944120757618700437058646593088490113593866188379857307542823222331924463095006855138846872149997334745140135576665796891592449363013519058152996134460863255189945007724745860734018620129468846458062295470189971223791191065287987853163734890318503208389598210357923348091568530651602119778233504810466365852375245710403352337209128871172833522971494524748915273721036175922758788965311431317065250554997713874259180735955927572867170217509657819698949152316522043640124700708583734989035160594886074211705969656665296924751255584428151519508322033343130458254853156679240391032198648181137137306664674533742609207848064840860746426230297928414271348667745505594999810945783457365319357590610743413827618288153930731233792356365670911397917153354839334882317444464001571807963795859339958946001805759102176912777141301469213739662134181709593832922003238517135863715170621207296621302167217029933859592111560076829462978806072702754770500299749945296918111916049980022532073108330466358795935999042015965553750090045217171539551164548074577384791265593083749263987556664216594880987171751902291229499681683265716733497231292094776603896763911418771053989442159061726490328239734129603284852938811689283475320468872183830535562269404336229354496031726648211695325303684482750997350196769676641677133513433757263054820306397399754132363544252088)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [170161387127416214230014561741316561927,270824178864266266725850121,3451190793542474701036875861570481865031316369938756066380314158177293,2387027691404276312182170590225,37783489987423336537107,170161711725198035909091651210752302100,276876482852898336198138901,1393964742047174118094245398239569719335959,2812710998254018736017188756504,2971207224918288568648252922905,20528215268028023045654385540897821,85080734054259980406329507454762228770,137394892082911251868049577824541670222937360997411,7493747368080310880662679352639337445022538800,19473371479665468778606130571254837,93547211562161028175344414271512174780365220518974,111665537477726665197657719152327564383,93547211562161029392378130639611159832523335933024,309521759789248006552525922,309521759915375184396983396,1393956765706000319089577135077272340143209,13630789516704225927270155629501548,3783299521305122719464814517358,2436495720376259463444413127791,309521760077478384851754097,30107896884560523598962,33945864616756353703029,309520579377813059704200314,36750364191111018454141,36454369571818324630655,305893801954967172131593348,309521760077504773130820742,51428246217545665883424039061216782190848973330597701625846966,34536232493505190305126,20771693319792293485995137892097387,20771653705711035615192017739718001,309522350283216752083869042,301058098604442265301818742,305893211515041625350086007,170161387157184810844229622547298393466,20771693301656044341999321574808958,85080896392775852466333774888106892674,2268163682245490015026214608262,301056475002731203686309257,272037975092747905303879053,15879459185294083261562702769874759899877088655,696981374102783342633197795423546388782480,210377887072715337828146581,301056475002632243613277590,20771653702081897495618814194490780,19554471391804572695708851207871906,32174923050122514111910,83313086966312599724521081349631027562460033752488,20771693316161088142038616201502122,2535592584787124941607737531819,10750244246118282125810377986682897910501481914,291386101679666075253611964,20771653687574787299893721257221567,28558900526093807769041019041914304,297423793991242603572075969,301056475146855187855187394,6866253562329629142746194541688702890490847162365997882823,142243623358560248810873879190975028680,33748837860482896313538425816596198233705331497661632946675167,19148892559436278196847410905619938,3451291181373977959973080691242995532314648135055659078155770843635171,278086146560290300984827364,257525994920620128942169574,1143446733721359471018352539157499779775219393219927545,2505856634630960251152500366842,302259940063625287484907004,85080896432375420562972393574148480509,2693845784153945568554172947967]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 23293170623924558912521596210426537406471722572456786784702435927823365798033931423403639358320137808615917055464565830878634963240415972315720421471180789002918682205778682483620105801492115873865356734615350238968323134674129614828159500996863027291691476226373511600853778186950954407335453891124224360317077539415990788265652459006007077772649481035737618171104564069772409932984879476129980824492729277332386518644313116506703635826820786929982132037025326177316689064476086116059555027758974706422328153535640596884156786969042483016968984625008698086896797496194688192754312881064418321528913914772301869469428555533744071795662221718408597204801571928168107620339057239084619760891570589769216950988387228395410562499278984696258455277809708015651150497030851230675345721660944191330514056839405550400655740496968822022910060393247977304572658659369030381537180870901615682359493912900472312569740138863972290727031761295254125313894931065486549451027418502851194206755203483899627465644147167050109158694799634392607040090847226770182137638405962742703746934852136242861746959989706277485610480890729094715323378003413614582496720078340956714946984966032097468677318208335534788936288132625422189549008858154866874834147848667070463935638312952119576711371272392031374803764956891739961071527306515465110707980774448651328511387218745872760810825933234646354167457230291634945552274824318540625692296013790062249826748159904788226415045292003216771205790138645658504231582331538075479828266508672083003766293603917867652018432976143669465377438396660808308349534223688170265031573076706321721515117812108648109009283669768417421576302456448711024815855979016256427894580739067843662654461438593024909648169886390229486026289056588169724519956413242616978498123177710212234726905616924790664744659437034873987734315892077775319781119814992650050225747093923562431014686078344667290490453218231971610458792210790168507637609632601913851772015463829380438112301350304523129668642224753339389932485336394807123531807809598752182092981128400718121919055021503397792625634863122738618756806109514940664177218421846838887510685452497160343300562545337391969074996320635797177753254419151701373043208675730039808957903710677167123018354827031982753126972421802069255237127141792769945590214281390100136161066135729803285285904269920771863900244658741147020261245478865782294302909438066416092829975563024787604046211598630654478333544842941743469765806889456481812472804696518382600901530189631080408990904147593674312942004232343755502891700099181619280228091599166527497612560901540065214122044249113972983759579174669454192954951768761399096818269040538647340353157286854020766142763385040890060224040564456769068616754283018821070879354788482233969066433598269546466362295930240162630522078875330910213375690626709742345420076366733237813972210686570570539464978137504941694964062818613424898220991714865854673875386565990064045109555093762253096672462309904525914044533903399168757170351221666979305339264188163426633451162921763450649804337481353361385319281751282685074623833883598246716785080672095775254895129925059703492133)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [142243623358560248810873894585479994880,30586745259802043801457001245646338,277157668168210337643746101874524069414,285340734711847585266703912,204719610572299531364437101500917489193,210377887631161691622088328,93547211611203566671877002220020161180856776662877,10214977356039682403244365502295870803732078443,2317695794469326204022318964588,286549955661304589926702966,233348806928121008575750007,272039155990646373058092922,272039155396120644710309755,233348806801969641474498428,2327604145468688690365982842750,170156843362579415745880324830982840191,2287990063621260711210505215873,20771693327044076849675096475049858,20528215253519584936564141585768323,170159439540713198145153936448849977220,18499667229615485884592015654788998,1393950783936590746759344862837563031035783,170159439827960020171019030526900313994,281713514260802380607266705,162184396351992309980552005928030052246,499305107032317927720132506,18580935525779334989997342729707420,170159439808148140149555456892262948765,10884010601031585976279825414739042883012403103,1339484334416875763322533155819742297333664,2535607090125460282161438662561,11419353709704913482343217798172637033112280998,6669923481219822672837445080562330263076218718661793423274,170156843342771166043794546039658389419,1263280359898743800436725557869263220645805,7356481490470721375609346451409478380420539518019067584430,37222684198515558790568457725490536367,36602375751213969350577,46773717442731091771663782874647922103297640275903,914762088851024560702198030319227180457923,93544713900518076949745063341094071291272135712749,93544713900518076949745063341092792251384433745904,3451291170324832104174072536710593226986574523132998258342857754320895]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 2286264681464737991452763883548071889971958097260774095720924846813150031284390302228084932808611612561268882349471321632715944949557596909319880806390898864987275648578133515889641326361819137913552810384359606468605598185039064493717370490330030348010823632019991908116498536327269459611516828763710822670495616953711576837728126786367696915363463462106905118189817829871760695126379450102311299705793313896457262433104129950261444647644822687115891471901001208107088466196539652981711079929014011369795390922570029462546624727777612432302246532144553848341127481454622632322740748505268156719207916076533340553057819384958019585041388040593697782130662621453835836870061422647921782178242379326745510173989053250836035295702100444040508601374897530785216005344971287845819130460988830560895106303362807730733630077385317676968261600640041528182027704577799256016799783114890254216926539627558487541379865947108628116154885986046818871134181632001127214617588962768928110685452658544655883983801153332101355103896841692737952282202400530005794511734344410624620619677201640825200489271444106827890222626437847558206456900152450735293959580954412990288475266339023391316950737905641280867760855969893051139199942418628902141279486546416868345944507175707642359561046826579264630669253390943968647221186585084535203079982974006391542294332742678059539147207168006694611210867038564686723421063223205905890316935667283760067548737770708618994369113239806249130626219802798303164238189549928283932923295306759045632107192693324007498292333087990100879944841458645147986024403620516788329338991367273022093860855541243754459869498473189942722279160664700564630100393928186035723845241347790344392291780783837525304065249564663838201634719765581214706436500541887834062072156185874283798985721554793411034465176167914018150622644254735474635848497640239431081165950718966818692704590237625165031012071448607150869242969589956315047642197611115232888236293312137437351069927878456611168897408772497907393491665212411997282864004942419927057325396692166682420797973908937881881940648906400751030168936767760438718546919703735261172779626991569721209414354223550112775279205285961241887191039275035061703735083159422551070971391024150344642552687695034642236578280506875721020367335188924854232220606709223356338406019573196496528152349025935103792615311599463535909061169627727993235454584347057807418524567964518339404569636060592617678912655154391406997821216979296443981493433218173569022849244860526522610423091660124008637117025358397906670421416791994015386270631269258010047412451362637847392816847051075189474264156844731408328064932066373495907226206093908062066204662896570113973184753251396123770730617888386126128124350218353325189216864153006207140064030126565608649608851615021243163400511956547932027123025622443229633303849428444849090822392237075122952108338914049814071197440209717130619179681595999591419001208117753206350495623586623086142772881836220881111853974750989457973218296572504563794297925408083892296305625323505168275026684483402169298421840030460479378693812007331354279907429946094650542858858966)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [93544713900518076949804495343312488349701546188850,93544713900518076949745059712546067289880174796852,766329623133746300032777629156202897990617040852099126,287751944694438015379021882,132938216061971130690700968302617043004,226096137472178576951812158,51428074524179985673474075331401990636582797865072011020345416,111665537477736337194654561732506984522,2268180606174235228270086070347,766318296273044086372311529144613838389046921175244878,766318296273044086372311529108344587916951564709699664,766318296273044086372311529055150671172199776826990673,766318296273044086372311529055150671172199776827252819,766318296273044086372311529101091032999263788587655252,628634167647026007525656591444682972593354326407043452068812824662,3451190793542474701036875727608119655515092784913802210338343654170711,28272154980699952750894085960610317709043262796175667283455451592689360988,628634167647026007525656591444682972593365205706564458384375160925,2015940294936802223946459031383418918131919878859980751409714809170807380533977184,83680603824388360724111989808516469056205231497320,460790293276024790528223875155984577134449068951384820054452117615,467374721029547815394469611554059701774454881896912968297763872880,736405378715251186172918918020445358923841586802729079,696982703574019445251869830145030343925883,1246944147830477876642532406299912469487742,28272154980699952750894085960610317709040909670181819756695328818786246784,10973213581825140541570022903572335800928706690,25256592911138064637706970965798880694250306506678314483413398392483108193877770150038,93544713900518076949745059709592966924627264577866,421294366539632542626812749339351015379703628344520757686840861014,3451243454911200932411959464912280731202941488168175842459660902998360,766325238628834307324023018101702682349599486657864105,766329988509155632758507180077409010269413368438628848,2357027847413961782533079750445576875978369486830582091869857146103038710369918680383308272324007842055191511219743097516666374463999]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 63385516247809722532881797776512068560310457359259637981840860945576906597920398040280411381257864097176204171310651121936959965583175581591385780823445540632962805236789656530025727476745544975516321925706771626887583569141421479410220434387609419455040647904790271439609993678307172042088736307407070825095195256215466136752164941444749293286531882087753681319740049553220070432055557093990896236127753225104936367793098645151622872766993480087786860390097481656236209108614893111750586070651813645527630341603235135015151903705144031098493536361327814253868790297222131425138760246127965435654468149160836219068044680134386281534569704403256254260986161741119422225924177151466358344247596046981270519695466650598941851774950518310287053607536844227330168343962296162872747463183826040198036268302867546412425015364799453116713926704083165290258430103304047601485368101169430260210431682522553404484786320288397744739490012007602541125792971541006388400471614122053833608518346317553354360305348862245020414928437700849486687823434749180247822583453953666453842340763809204977042001765208438730184736314389477327290613605524618630325815545656479980443796040014885745901239449120321676266623696418199393426648728607499408766783883589212505403803232587800565646446484337794268695591774062566170056816190767322139703875328472274788533946826823148860678438423472479516735763816633258326021048304081931508798786124348690533469501917783361792232197816606828320969982953877901563491697963362400037113122841866683026643942808091755230783435520768770418610575443385363390439640236232150521980295005611826413771978230527921433117240250844492084416675650577974362951856007024189806047150005609809268205723196780805236621259485979067769602902671971918829031063532279404187406705476874601248397729342490591479056574763855944595384663676387331580626007487549335506989198971053442377063305810959812772594820568159301425505232291017044272016784315208420176903277836495991669029654960763618783920853476256220185409669022582130164617582873198015901033750233925898463549553618416853109216249576633787068985306601491929060208130628237056802225057640530015376934616858580883780493911279810071874704630955287734936609668229015893468778167381497404648124010242677877516312033116454750955152201068269528691308818480087274543319603864268315359976382088149425913545363041354926334094798878367773981000511909832976524877084136378003526167326012534586098686113916943324837478246049095764839488748018491951817187818976797509492162501050341062179513174551149121406163678471198151666108441312693537919327441861722981936782645500660985630404206340477479402101990684602256834365767351419055978198403134196587713743228943628371878393916154155675638178408595417926990324078378311884177075728872497261281261261149391433124573134435749475638776989637599019512645086348882868637597734657622148755042992447839324527645542545280408370392265739784879477314416862889567515052460480305517336721555025388924071269079155464105612511659784260922253200113338147626209017989237332744)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393924860663981392230764920996354105549570]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 259 s9 8704 (Replay.Compact.unpack 259 8704 109791021519405231512293657229413051280553235422950324308216835215819786493131711079779120114800737583497744649443061847698845335101346405116263650391970455306418210665163498008323239348682460157712995320823793572244893515236637579717384859527698280023235355171095983390565466708009407837701202200139995945197004995705876101045171652521887750567129037638125670686561282719078651665723779869851755838649224564486518727383508750826820152189041956640459253103046855000305770024151355998688716992559305879005073306598784699360107229449285623177727110552630726533252837594671335601895994701522215609505885546223862065224560474310135318794007007595190089009590556378303769754676130250599582458725620861223099568163359927001512249034688945263916557281125329603633673466260304042850164941255905645692651349095462340827726750109452790724090442206363553025767689270929906915378959198775720227504955142789763890028473872602812987108426688406951158072341661189353500521586189141916167937540027860917573688505522559212510343650472785906968583221181455804980959149613238549810703077475638275812622296715705917101034905611016711719069889196376981799290440803727074084488769506995486499893584242030400604573504649260172973138147297998273304415562227316704617018511503044603856055876148015214274076377847324777931270806954625182668282967526707389190691521563967942023355683804175920)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436725927105716460822462364039229865549054070396867535962112 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8962
  rw [show get s10 8962 = 115792089237316195436725927105716460822462364039229865549054070396867535962112 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have bit5 : assign z 96 = true := by
    have eq : assign z 96 = true ↔ Seen z 31 1 := cell (x:=31) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 78 = false := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (115792089237316195436725927105716460822462364039229865549054070396867535962112 : Nat).testBit i → i=40 ∨ i=45 ∨ i=53 ∨ i=156 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436725927105716460822462364039229865549054070396867535962112 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436725927105716460822462364039229865549054070396867535962112 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436725927105716460822462364039229865549054070396867535962112 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=53 ∨ i.val=156 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
