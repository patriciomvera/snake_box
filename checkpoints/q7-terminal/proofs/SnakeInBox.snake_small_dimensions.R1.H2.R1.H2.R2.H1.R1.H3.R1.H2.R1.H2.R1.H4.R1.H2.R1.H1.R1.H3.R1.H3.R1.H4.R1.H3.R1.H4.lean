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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (leaf 638797008801739530532833755139)))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (leaf 10939834499))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 58638879653990817760051331) (leaf 1089541)) (.fork (leaf 11545476112387) (leaf 11545744547843))) (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))) (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 90719709601923))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 7231862348606289805445) (.fork (leaf 1105927) (leaf 39033266823171)))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 109410601984131))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 109412615250051) (leaf 1122313)))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 22541666164741)) (.fork (leaf 22541666230281) (leaf 40134926016521))) (.fork (.fork (leaf 40134926082057) (leaf 84122371432581)) (.fork (leaf 110511187370117) (.fork (leaf 7379454317793297612932) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 41232558546947) (leaf 41232692764675)) (.fork (leaf 41233498071043) (leaf 41234571812867))) (.fork (.fork (leaf 111609893707907) (leaf 111610027925635)) (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 42334217707533)) (.fork (leaf 86321394720901) (leaf 112710479126669))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 7527046280383705464964) (.fork (leaf 25840603766799) (leaf 81605370723245044522893318)))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 7600770206283894702214)) (.fork (leaf 7600842263877932630150) (leaf 7600842271574514024582))) (.fork (.fork (leaf 44531361882121) (leaf 44533509398537)) (.fork (leaf 82208726765350394861289480) (leaf 82209907429036952849072140)))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114910844559501) (leaf 7674566190327676371080))) (.fork (.fork (leaf 7674638256168252850316) (leaf 7674638256168252850312)) (.fork (leaf 7674638256168252833928) (.fork (leaf 12645793161219) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 83023128322179)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008611373187) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 7748434236364146507923) (leaf 1220629))))) (.fork (.fork (.fork (leaf 29138736029715) (leaf 29139004465171)) (.fork (leaf 46732801122323) (leaf 29139004497941))) (.fork (.fork (leaf 29138736029701) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46732801187861) (leaf 46732801122309)))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 86321931657363)) (.fork (leaf 99516339626131) (leaf 117108525670547))) (.fork (.fork (leaf 86321931657349) (leaf 117108525703317)) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 7822230218758660702340)) (.fork (leaf 1237015) (leaf 47830836387863))) (.fork (.fork (leaf 84023517546404981246148614) (leaf 100615582834835)) (.fork (leaf 100615985504407) (.fork (leaf 118209782161559) (leaf 100615985488019)))))) (.fork (.fork (.fork (.fork (leaf 118209782145171) (leaf 118209782210711)) (.fork (leaf 7895918115861830975622) (leaf 1253401))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 101715631349911) (leaf 119307280507017))) (.fork (.fork (leaf 119309428007063) (leaf 119309428007061)) (.fork (leaf 6789122479188201341064) (.fork (leaf 7969822190145161576596) (leaf 7969822190145161560200)))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 1269787) (leaf 85231410240267290920763402)) (.fork (leaf 85232590957988797898440714) (leaf 87421711769747))) (.fork (.fork (leaf 102815008792731) (leaf 102814874558611)) (.fork (leaf 120409073885339) (leaf 120407194820755)))) (.fork (.fork (.fork (leaf 120409073901723) (leaf 1286173)) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (.fork (leaf 121506572230797) (leaf 6936696433977169445004)) (.fork (leaf 8117414157133615939732) (.fork (leaf 8117414157133615939724) (leaf 8117414155484147122316)))))) (.fork (.fork (.fork (.fork (leaf 8117414157133615890572) (leaf 1302559)) (.fork (leaf 86440483642843358226989070) (leaf 86441664234464075638292494))) (.fork (.fork (leaf 86441664369572614550798358) (leaf 86441664369572614550798350)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 86441664369572064459407374) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104910)) (.fork (leaf 8191210140627843072142) (leaf 8191210140077751713934))) (.fork (.fork (leaf 1318945) (leaf 18144022437905)) (.fork (leaf 53328528793625) (.fork (leaf 53328528793617) (leaf 53328528744465)))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 88521357631633) (leaf 106113677910173)) (.fork (leaf 123705863954589) (leaf 106113677910161))) (.fork (.fork (leaf 123708011454623) (leaf 88521223381137)) (.fork (leaf 106113677893785) (leaf 123705863938201)))) (.fork (.fork (.fork (leaf 106113677893777) (leaf 123705863938193)) (.fork (leaf 123708011454621) (leaf 106113677861009))) (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 91820295217283) (.fork (leaf 94019318472835) (leaf 94019452690563)))))) (.fork (.fork (.fork (.fork (leaf 124806046703747) (leaf 1351717)) (.fork (leaf 29139809902627) (leaf 29140078338083))) (.fork (.fork (leaf 29140078370853) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 29140078338053))))) (.fork (.fork (.fork (leaf 55528894341157) (leaf 6641602578041397330052)) (.fork (leaf 8412526040113757855906) (leaf 8412526040113757855876))) (.fork (.fork (leaf 1368103) (leaf 25841275035683)) (.fork (leaf 56628003282983) (.fork (leaf 100617059360931) (leaf 127005875298467)))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 8486285992611741450374)) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678565896) (leaf 1400875)))) (.fork (.fork (.fork (leaf 25841543503907) (leaf 32438747504683)) (.fork (leaf 90068884532267569981440010) (leaf 102816082665643))) (.fork (.fork (leaf 102815948431523) (leaf 129205167038635)) (.fork (leaf 102816082649251) (.fork (leaf 129205167055019) (leaf 129205167022243)))))) (.fork (.fork (.fork (.fork (leaf 8633859947400709554314) (leaf 1417261)) (.fork (leaf 59926403964941) (leaf 59927477755949))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188))))) (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 97318390292621)) (.fork (leaf 130304007577771) (leaf 6936768500368374268044))) (.fork (.fork (leaf 8707709976289488486540) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61026049810471) (leaf 61027123585063)))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894)) (.fork (leaf 97318524510375) (.fork (leaf 97318524510351) (leaf 131403519221931))))) (.fork (.fork (.fork (leaf 97318524477583) (leaf 131403384971431)) (.fork (leaf 131403384938639) (leaf 7010555477762724118670))) (.fork (.fork (leaf 8781505959783715651726) (leaf 8781505959783715618958)) (.fork (leaf 8781505959233624260750) (.fork (leaf 1450033) (leaf 26941189365801)))))) (.fork (.fork (.fork (.fork (leaf 26941189365777) (leaf 62125695688749)) (.fork (leaf 26941189333009) (leaf 62125695688745))) (.fork (.fork (leaf 62125695688721) (leaf 26941055115281)) (.fork (leaf 62125695672361) (.fork (leaf 62125695672337) (leaf 62125695639569))))) (.fork (.fork (.fork (leaf 106114751783085) (leaf 132503030849709)) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 132504104607889) (.fork (leaf 8855234388183685070992) (leaf 1466419)))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 63225610018867) (leaf 63225878454323)) (.fork (leaf 63225475784739) (leaf 63225475784723))) (.fork (.fork (leaf 133602945179827) (leaf 133603213615283)) (.fork (leaf 133603213631667) (leaf 133602945163427)))) (.fork (.fork (.fork (leaf 133602945163411) (leaf 133603213598883)) (.fork (leaf 133603213598867) (leaf 1482805))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 101716973625493)) (.fork (leaf 6936804533563976614036) (leaf 9002857885867424759972))) (.fork (.fork (leaf 9002857885867424759956) (leaf 9002857885867424645268)) (.fork (leaf 1499191) (.fork (leaf 100617327796375) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (leaf 9076653869361651925142)) (.fork (leaf 9076626847213796245654) (leaf 9076653869361651826838))) (.fork (.fork (leaf 9076653868811560468630) (leaf 1515577)) (.fork (leaf 31339638497305) (.fork (leaf 66524279119913) (leaf 66524279119897)))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66524279021593) (leaf 106115288719541)) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (.fork (leaf 136901614297241) (leaf 136902151184565)) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (.fork (leaf 94905178124558541550665770) (leaf 105015911211163)) (.fork (leaf 102816351084699) (leaf 7010609527555859234970))) (.fork (.fork (leaf 9224227824150620029098) (leaf 9224227824150620029082)) (.fork (leaf 9224227824150619963546) (.fork (leaf 9224218816401005428890) (leaf 9224227823600260169882)))))) (.fork (.fork (.fork (.fork (leaf 33539064504365) (leaf 68723570860077)) (.fork (leaf 68723570810925) (leaf 1564735))) (.fork (.fork (leaf 69823216705583) (leaf 69823216607263)) (.fork (leaf 96111964126363120197550110) (.fork (leaf 106115691405495) (leaf 106115691405487))))) (.fork (.fork (.fork (leaf 106115691405471) (leaf 140200686117051)) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117023) (.fork (leaf 105015911309487) (leaf 105015911309471)))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140200551866551) (leaf 105015911243935)) (.fork (leaf 140200551866543) (leaf 140200551866527))) (.fork (.fork (leaf 105015642808479) (leaf 140200551833775)) (.fork (leaf 140200551833759) (leaf 1581121)))) (.fork (.fork (.fork (leaf 106115288670369) (leaf 7121298999747529801888)) (.fork (leaf 9445602264933595545776) (leaf 9445602264933595545760))) (.fork (.fork (leaf 9445602264933595480224) (leaf 9445602264933327044768)) (.fork (leaf 9445602263833815416992) (.fork (leaf 1613893) (leaf 55530236715013)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 125908377215173) (leaf 125907571875973)) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 7822338331541218279556)) (.fork (leaf 8412634141899923931268) (leaf 70))) (.fork (.fork (leaf 198) (leaf 4899528711)) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 13893181639) (leaf 14430052551)) (.fork (leaf 13490512007) (leaf 14430101703))) (.fork (.fork (leaf 15503843527) (leaf 15503909063)) (.fork (leaf 14430036103) (leaf 15503777927)))) (.fork (.fork (.fork (leaf 69521130762156212991049862) (leaf 1646665)) (.fork (leaf 57729259987013) (leaf 44535120453641))) (.fork (.fork (leaf 57730333745223) (leaf 57729259986953)) (.fork (leaf 114912455614661) (.fork (leaf 119310502125765) (leaf 128106595147973)))))) (.fork (.fork (.fork (.fork (leaf 110514274869385) (leaf 119311039013063)) (.fork (leaf 128107132035271) (leaf 128107668906183))) (.fork (.fork (leaf 119310502125705) (leaf 128106595147913)) (.fork (leaf 74) (.fork (leaf 202) (leaf 7181279307))))) (.fork (.fork (.fork (leaf 5167996939) (leaf 6107521035)) (.fork (leaf 7181262859) (leaf 817072465783336024931681452042))) (.fork (.fork (leaf 13893214411) (leaf 14698520779)) (.fork (leaf 15772262603) (.fork (leaf 13758980235) (leaf 15772278987)))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 15772377291) (leaf 14698504331)) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 51132727140427) (leaf 44535388921869)))) (.fork (.fork (.fork (leaf 51132458688581) (leaf 59929625469003)) (.fork (leaf 114912724082885) (leaf 121510062301387))) (.fork (.fork (leaf 130306155323595) (leaf 114912724082829)) (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397)))))) (.fork (.fork (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 8707854109071898083468))) (.fork (.fork (leaf 1695823) (leaf 44535523139655)) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))))) (.fork (.fork (.fork (leaf 114912858300615) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 113813078204559))) (.fork (.fork (leaf 1712209) (leaf 62128917192781)) (.fork (leaf 53331750395921) (.fork (leaf 62128917192777) (leaf 62128917192721)))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 101553901283135817486237712)) (.fork (leaf 123709085556937) (leaf 132505178579145))) (.fork (.fork (leaf 132506252353741) (leaf 132505178579089)) (.fork (leaf 132506252353737) (leaf 132506252353681)))) (.fork (.fork (.fork (leaf 8855446076609906966728) (leaf 8265082710607389065360)) (.fork (leaf 8855378520966094717072) (leaf 63227757764691))) (.fork (.fork (leaf 63228026200147) (leaf 63227623530515)) (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475)))))) (.fork (.fork (.fork (.fork (leaf 133605361344659) (leaf 8043744303020015894674)) (.fork (leaf 1744981) (leaf 51133264076821))) (.fork (.fork (leaf 48933972254741) (leaf 102762974726248130400632900)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 119311307530389))))) (.fork (.fork (.fork (leaf 121510330785989) (leaf 9003002018649834406084)) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (.fork (leaf 9002984002601856041108) (leaf 9003002017000365523092)) (.fork (leaf 9003002018649834291348) (.fork (leaf 1761367) (leaf 52232775721031)))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 119311441748167)) (.fork (leaf 122610110881991) (leaf 135804250415303))) (.fork (.fork (leaf 119311441649815) (leaf 122609976631495)) (.fork (leaf 118211661586583) (leaf 122609976533143)))) (.fork (.fork (.fork (leaf 9076798002144061571222) (leaf 1777753)) (.fork (leaf 53332287348821) (leaf 66526426882133))) (.fork (.fork (leaf 66526963769431) (leaf 53332287348761)) (.fork (leaf 66526426882073) (.fork (leaf 66526963769429) (leaf 53332287332377)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 66526426865689)) (.fork (leaf 66526963769417) (leaf 66526963769369))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033)))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 136903761928345)) (.fork (leaf 8265118743802991411352) (leaf 9150562459341049888920))) (.fork (.fork (leaf 9150593986187843141784) (leaf 1794139)) (.fork (leaf 52233044189259) (.fork (leaf 51133398212635) (leaf 104576584825608357357961242))))) (.fork (.fork (.fork (leaf 122610379350219) (leaf 121510733439179)) (.fork (leaf 121510733373595) (leaf 122610245066955))) (.fork (.fork (leaf 122610245001371) (leaf 120410684874907)) (.fork (leaf 9224371956933029675162) (.fork (leaf 1810525) (leaf 53332555817045)))))) (.fork (.fork (.fork (.fork (leaf 68725987057755) (leaf 68725718605909)) (.fork (leaf 68725987057749) (leaf 68725987057741))) (.fork (.fork (leaf 68725987057693) (leaf 68725718556749)) (.fork (leaf 68725718556701) (.fork (leaf 105180088500219139439820828) (leaf 105181121517887267174711324))))) (.fork (.fork (.fork (leaf 123709890978005) (leaf 139103322218715)) (.fork (leaf 123709890977949) (leaf 139103053766869))) (.fork (.fork (leaf 121510733455517) (leaf 139103053766813)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (leaf 121510330736797))) (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 1826911) (leaf 69825498701915)))) (.fork (.fork (.fork (leaf 53332690034719) (leaf 69825498701911)) (.fork (leaf 53332690001951) (leaf 69825498701855))) (.fork (.fork (leaf 69825364451359) (leaf 69825364418591)) (.fork (leaf 140202833862875) (.fork (leaf 123710025195679) (leaf 140202833862871)))))) (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699612319)) (.fork (leaf 9371954918371161194702) (leaf 8265145767599913156766))) (.fork (.fork (leaf 9371954918371161129118) (leaf 9371950412022486253726)) (.fork (leaf 1843297) (.fork (leaf 53332690051161) (leaf 106390194929471084095537232))))) (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))) (.fork (.fork (leaf 123709890961569) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (.fork (leaf 9445746397716005191840) (leaf 9445746397716005126304)))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (leaf 9445746396616225063072)) (.fork (leaf 63229100073059) (leaf 133606166798563))) (.fork (.fork (leaf 133606435234019) (leaf 133606032564387)) (.fork (leaf 133606435250403) (leaf 1876069)))) (.fork (.fork (.fork (leaf 107598678076773038304280612) (leaf 107598678058756990325784612)) (.fork (leaf 107598678076771388835266596) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307497681093) (leaf 125909316706469)) (.fork (leaf 9003074085041039229124) (.fork (leaf 9003074085041039229092) (leaf 8707908163813707907236)))))) (.fork (.fork (.fork (.fork (leaf 9003056068993060733092) (leaf 9003074083391570215076)) (.fork (leaf 9003074085041038983332) (leaf 61029942616135))) (.fork (.fork (leaf 57731273252903) (leaf 61029808365639)) (.fork (leaf 61029808136231) (.fork (leaf 131407277777095) (leaf 135805324288199))))) (.fork (.fork (.fork (leaf 128108608413863) (leaf 131407143297191)) (.fork (leaf 9076870068535266394278) (leaf 1908841))) (.fork (.fork (leaf 57731273498665) (leaf 62129454243881)) (.fork (leaf 66527500754985) (.fork (leaf 66528037642341) (leaf 62129454227497)))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66528037642281) (leaf 62129453998121))) (.fork (.fork (leaf 66527500509225) (leaf 132506789404901)) (.fork (leaf 136904835916005) (leaf 136905372803303)))) (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136904835899593) (leaf 136905372803273))) (.fork (.fork (leaf 8855486620552901755048) (leaf 9150634525732254580904)) (.fork (leaf 9150666052579047833768) (.fork (leaf 1925227) (leaf 61030211084363)))))) (.fork (.fork (.fork (.fork (leaf 59930564976683) (leaf 61030076604459)) (.fork (leaf 131407546245323) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 138004750229707)) (.fork (leaf 131407411765419) (.fork (leaf 129207851638955) (leaf 138004481532075))))) (.fork (.fork (.fork (leaf 9224444023324234498218) (leaf 1941613)) (.fork (leaf 62129722712165) (leaf 68727060930667))) (.fork (.fork (leaf 62129722712109) (leaf 59930565189677)) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662989)))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (.fork (leaf 68726792429645) (leaf 68726792429613)) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (.fork (leaf 132507057873125) (leaf 139104396091627)) (.fork (leaf 139104127639781) (leaf 139104396091621))) (.fork (.fork (leaf 132507057823949) (leaf 132507057823917)) (.fork (leaf 139104396091597) (.fork (leaf 139104396091565) (leaf 132507057627309)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (leaf 8855504637150434525356))) (.fork (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)) (.fork (leaf 1957999) (.fork (leaf 69826572574827) (leaf 69826572574823))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))) (.fork (.fork (leaf 132507192090855) (leaf 140203907735787)) (.fork (leaf 132507192090799) (.fork (leaf 140203907735783) (leaf 132507192058031)))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 140203773485231)) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (.fork (leaf 8855513644349823500462) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 111225898279995991999184944)))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (leaf 132507191877809))) (.fork (.fork (leaf 132507057660081) (leaf 132506789224625)) (.fork (leaf 9445818464107210014928) (.fork (leaf 9445818464107210014896) (leaf 9445818464107209818288)))))) (.fork (.fork (.fork (.fork (leaf 9445818464106941382832) (leaf 9445818463007429755056)) (.fork (leaf 114) (leaf 242))) (.fork (.fork (leaf 7986913395) (leaf 8255348851)) (.fork (leaf 7852679219) (.fork (leaf 8255365235) (leaf 7986896995))))) (.fork (.fork (.fork (leaf 7986896979) (leaf 7986896947)) (.fork (leaf 8255332451) (leaf 8255332435))) (.fork (.fork (leaf 8255332403) (leaf 7718330451)) (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691)))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16846332147) (leaf 16443662563)) (.fork (leaf 16443662547) (leaf 16443662515))) (.fork (.fork (leaf 16846348531) (leaf 16577880291)) (.fork (leaf 16577880275) (leaf 16577880243)))) (.fork (.fork (.fork (leaf 16846315747) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))) (.fork (.fork (leaf 16309313715) (leaf 16309182643)) (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123)))))) (.fork (.fork (.fork (.fork (leaf 66528306159717) (leaf 66528306159701)) (.fork (leaf 66528306159669) (leaf 68727329415269))) (.fork (.fork (leaf 68727329415253) (leaf 68727329415221)) (.fork (leaf 64329148571733) (.fork (leaf 64329148571701) (leaf 64329148440629))))) (.fork (.fork (.fork (leaf 139104933028083) (leaf 136905641320677)) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (.fork (leaf 139104664576229) (leaf 139104664576213)) (.fork (leaf 139104664576181) (.fork (leaf 134706483732693) (leaf 134706483732661)))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 134706483601589) (leaf 2023543)) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 69826975260775)) (.fork (leaf 69826975260759) (leaf 140204444672243)))) (.fork (.fork (.fork (leaf 136905775538407) (leaf 136905775538391)) (.fork (leaf 136905775538359) (leaf 140204310421735))) (.fork (.fork (leaf 140204310421719) (leaf 140204310421687)) (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 70926621024345) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 9445854497302812360920) (leaf 9445854497302812360888)) (.fork (leaf 9445854497302812229816) (leaf 9187586568371679461560))) (.fork (.fork (leaf 9445854497302006923448) (leaf 9445854496202495295672)) (.fork (leaf 2056315) (.fork (leaf 69827377979507) (leaf 68727732068459)))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 68727732068443) (leaf 68727732068411)) (.fork (leaf 69827243696235) (leaf 69827243696219))) (.fork (.fork (leaf 69827243696187) (leaf 140204713140467)) (.fork (leaf 139105067229419) (.fork (leaf 139105067229403) (leaf 139105067229371))))) (.fork (.fork (.fork (leaf 140204578857195) (leaf 140204578857179)) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (.fork (leaf 138005018534075) (leaf 2072701)) (.fork (leaf 70926889492573) (.fork (leaf 114852675792889672658419804) (leaf 114852675792889672658419772)))))) (.fork (.fork (.fork (.fork (leaf 114852675792889672658288700) (leaf 114852675792889672121417788)) (.fork (leaf 114852565098911132447113276) (leaf 114852675792886373586534460))) (.fork (.fork (leaf 9445872513900345131228) (leaf 9445872513900345131196)) (.fork (leaf 9445872513900345000124) (.fork (leaf 9445872513899808129212) (leaf 9335178535360133824700))))) (.fork (.fork (.fork (leaf 9445872510601273245884) (leaf 2089087)) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))) (.fork (.fork (leaf 115457138711704186634616894) (leaf 115457138711704186097745982)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 9445881521099734106334) (leaf 9445881521099734106302)))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 9445881521099733975230) (leaf 9445881521099197104318)) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841377) (leaf 70927023808625)))) (.fork (.fork (.fork (leaf 70927023808609) (leaf 70927023743073)) (.fork (leaf 70926889590897) (leaf 70926889590881))) (.fork (.fork (leaf 70926889525345) (leaf 70926621089889)) (.fork (leaf 3162371) (.fork (leaf 3187075) (leaf 3195139)))))) (.fork (.fork (.fork (.fork (leaf 3219847) (leaf 3227907)) (.fork (leaf 3252619) (leaf 3260675))) (.fork (.fork (leaf 3285391) (leaf 3326211)) (.fork (leaf 3350935) (.fork (leaf 3416479) (leaf 3449251))))) (.fork (.fork (.fork (leaf 3482023) (leaf 3514795)) (.fork (leaf 3547567) (leaf 3383707))) (.fork (.fork (leaf 3326223) (leaf 3375377)) (.fork (leaf 3408145) (.fork (leaf 3440913) (leaf 3457297)))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3490065) (leaf 3178773)) (.fork (leaf 3277077) (leaf 3326229))) (.fork (.fork (leaf 3277079) (leaf 3375385)) (.fork (leaf 3408153) (leaf 3424537)))) (.fork (.fork (.fork (leaf 3490073) (leaf 3522841)) (.fork (leaf 3277083) (leaf 3326235))) (.fork (.fork (leaf 3359007) (leaf 3440927)) (.fork (leaf 3473695) (.fork (leaf 3490079) (leaf 3522847)))))) (.fork (.fork (.fork (.fork (leaf 3375401) (leaf 3408169)) (.fork (leaf 3424553) (leaf 3457321))) (.fork (.fork (leaf 3506473) (leaf 3522857)) (.fork (leaf 3244331) (.fork (leaf 3375405) (leaf 3391789))))) (.fork (.fork (.fork (leaf 3440941) (leaf 3457325)) (.fork (leaf 3506477) (leaf 3522861))) (.fork (.fork (leaf 3359023) (leaf 3408175)) (.fork (leaf 3457327) (.fork (leaf 3506479) (leaf 3375413)))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3391797) (leaf 3424565)) (.fork (leaf 3473717) (leaf 3506485))) (.fork (.fork (leaf 3522869) (leaf 3359035)) (.fork (leaf 3244351) (leaf 3350935)))) (.fork (.fork (.fork (leaf 3547567) (leaf 3227973)) (.fork (leaf 3342661) (leaf 3162439))) (.fork (.fork (leaf 3211591) (leaf 3227975)) (.fork (leaf 3260743) (.fork (leaf 3342663) (leaf 3162443)))))) (.fork (.fork (.fork (.fork (leaf 3195211) (leaf 3244363)) (.fork (leaf 3260747) (leaf 3342667))) (.fork (.fork (leaf 3178833) (leaf 3211601)) (.fork (leaf 3244369) (.fork (leaf 3391829) (leaf 3424597))))) (.fork (.fork (.fork (leaf 3490133) (leaf 3539285)) (.fork (leaf 3359063) (leaf 3424599))) (.fork (.fork (leaf 3490135) (leaf 3178841)) (.fork (leaf 3359067) (.fork (leaf 3490139) (leaf 3178845)))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3277149) (leaf 3375457)) (.fork (leaf 3408225) (leaf 3440993))) (.fork (.fork (leaf 3490145) (leaf 3514795)) (.fork (leaf 3539297) (.fork (leaf 3391845) (leaf 3424613))))) (.fork (.fork (.fork (leaf 3457381) (leaf 3539301)) (.fork (leaf 3211631) (leaf 3244399))) (.fork (.fork (leaf 3285391) (leaf 3342703)) (.fork (leaf 3375473) (.fork (leaf 3408241) (leaf 3441009)))))) (.fork (.fork (.fork (.fork (leaf 3457393) (leaf 3482023)) (.fork (leaf 3539313) (leaf 3252619))) (.fork (.fork (leaf 3375481) (leaf 3408249)) (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3473785))))) (.fork (.fork (.fork (leaf 3506553) (leaf 3539321)) (.fork (leaf 3187075) (leaf 3219847))) (.fork (.fork (leaf 3375485) (leaf 3391869)) (.fork (leaf 3416479) (.fork (leaf 3441021) (leaf 3473789)))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 3506557) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))) (.fork (.fork (leaf 3408255) (leaf 3441023)) (.fork (leaf 3473791) (leaf 3539327)))) (.fork (.fork (.fork (leaf 67) (leaf 195)) (.fork (leaf 90119) (leaf 1138695))) (.fork (.fork (leaf 1105931) (leaf 9663807495)) (.fork (leaf 9664782352) (.fork (leaf 10200743943) (leaf 10201653272)))))) (.fork (.fork (.fork (.fork (leaf 10603446279) (leaf 10604306462)) (.fork (leaf 11677319175) (leaf 11678048302))) (.fork (.fork (leaf 647175) (leaf 1695751)) (.fork (leaf 1105999) (.fork (leaf 1695879) (leaf 14227767303))))) (.fork (.fork (.fork (leaf 14228185172) (leaf 15033171975)) (.fork (leaf 15033491552) (leaf 15301640199))) (.fork (.fork (leaf 15301927012) (leaf 16107044871)) (.fork (leaf 16107233392) (.fork (leaf 16643981319) (leaf 16644104312)))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 16912449543) (leaf 16912539772)) (.fork (leaf 17046683655) (leaf 17046757502))) (.fork (.fork (leaf 9663807499) (leaf 10200743947)) (.fork (leaf 10201686040) (leaf 10603446283)))) (.fork (.fork (.fork (leaf 10604339230) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 647179))) (.fork (.fork (leaf 1695755) (leaf 1138767)) (.fork (leaf 1695883) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 15301640203) (leaf 15301959780))) (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 16912449547))))) (.fork (.fork (.fork (leaf 16912572540) (leaf 17046683659)) (.fork (leaf 17046790270) (leaf 83572547584016))) (.fork (.fork (leaf 86871082516496) (leaf 95667175669776)) (.fork (leaf 9664323600) (.fork (leaf 13892714512) (leaf 116557896908816)))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 123154966773776) (leaf 125353990062096)) (.fork (leaf 131951059927056) (leaf 136349106503696))) (.fork (.fork (leaf 138548129792016) (leaf 139647641436176)) (.fork (leaf 86871619387416) (leaf 95667712540696)))) (.fork (.fork (.fork (leaf 10201194520) (leaf 13892780056)) (.fork (leaf 116558433779736) (leaf 123155503644696))) (.fork (.fork (leaf 125354526933016) (leaf 131951596797976)) (.fork (leaf 136349643374616) (.fork (leaf 138548666662936) (leaf 139648178307096)))))) (.fork (.fork (.fork (.fork (leaf 95668115193886) (leaf 10603847710)) (.fork (leaf 13892829214) (leaf 116558836432926))) (.fork (.fork (leaf 123155906297886) (leaf 125354929586206)) (.fork (leaf 131951999451166) (.fork (leaf 136350046027806) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (leaf 11677589550)) (.fork (leaf 13892960302) (leaf 116559910174766))) (.fork (.fork (leaf 123156980039726) (leaf 125356003328046)) (.fork (leaf 131953073193006) (.fork (leaf 136351119769646) (leaf 138550143057966)))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 139649654702126) (leaf 14227767375)) (.fork (leaf 14228774996) (leaf 15033172047))) (.fork (.fork (leaf 15034081376) (leaf 15301640271)) (.fork (leaf 15302516836) (.fork (leaf 16107044943) (leaf 16107823216))))) (.fork (.fork (.fork (leaf 16643981391) (leaf 16644694136)) (.fork (leaf 16912449615) (leaf 16913129596))) (.fork (.fork (leaf 17046683727) (leaf 17047347326)) (.fork (leaf 123159530176596) (.fork (leaf 125358553464916) (leaf 131955623329876)))))) (.fork (.fork (.fork (.fork (leaf 136353669906516) (leaf 138552693194836)) (.fork (leaf 139652204838996) (leaf 125359358771296))) (.fork (.fork (leaf 131956428636256) (leaf 136354475212896)) (.fork (leaf 138553498501216) (.fork (leaf 139653010145376) (leaf 131956697071716))))) (.fork (.fork (.fork (leaf 136354743648356) (leaf 138553766936676)) (.fork (leaf 139653278580836) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 139654083887216)) (.fork (leaf 138555109113976) (.fork (leaf 139654620758136) (leaf 139654889193596)))))))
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
  ⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)),(m.pinC 0 1 (by decide))⟩,⟨(m.upC 0 0 [1, 2] (by decide)),(m.upC 0 0 [1, 4] (by decide))⟩⟩,⟨⟨(m.upC 0 0 [2, 8] (by decide)),(m.upC 0 0 [2, 16] (by decide))⟩,⟨(m.upC 0 0 [4, 8] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [1, 2] (by decide)),(m.upC 0 1 [1, 4] (by decide))⟩,⟨(m.upC 0 1 [1, 8] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨⟨(m.upC 0 1 [2, 8] (by decide)),(m.upC 0 1 [2, 16] (by decide))⟩,⟨(m.upC 0 1 [4, 8] (by decide)),⟨(m.upC 0 1 [4, 16] (by decide)),(m.upC 0 1 [8, 16] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)),(m.sepC 1 (by decide))⟩,⟨(m.upC 1 0 [0, 3, 9] (by decide)),(m.upC 1 0 [0, 5, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 17] (by decide)),(m.upC 1 0 [0, 9, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 3, 5] (by decide)),⟨(m.upC 1 1 [0, 3, 9] (by decide)),(m.upC 1 1 [0, 3, 17] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 9] (by decide))⟩,⟨(m.upC 1 1 [0, 5, 17] (by decide)),(m.upC 1 1 [0, 9, 17] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)),(m.upC 1 1 [0, 17, 33] (by decide))⟩,⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),⟨(m.sepC 2 (by decide)),(m.upC 2 0 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)),(m.upC 2 0 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),(m.upC 2 1 [0, 10, 34] (by decide))⟩,⟨(m.upC 2 1 [0, 18, 34] (by decide)),(m.sepC 3 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 3 0 [1, 7, 19] (by decide)),(m.upC 3 0 [1, 11, 19] (by decide))⟩,⟨(m.upC 3 0 [7, 11, 19] (by decide)),(m.upC 3 0 [7, 19, 35] (by decide))⟩⟩,⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)),(m.upC 3 1 [1, 7, 11] (by decide))⟩,⟨(m.upC 3 1 [1, 11, 35] (by decide)),⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)),(m.sepC 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 0 [0, 12, 36] (by decide)),(m.upC 4 0 [0, 20, 36] (by decide))⟩⟩,⟨⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩,⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 5 0 [7, 13, 21] (by decide)),(m.upC 5 0 [7, 21, 37] (by decide))⟩,⟨(m.upC 5 1 [7, 1, 13] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩⟩,⟨⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 5 1 [13, 21, 37] (by decide))⟩,⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)),⟨(m.upC 6 0 [7, 14, 22] (by decide)),(m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))⟩,⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)),(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨(m.upC 7 0 [5, 3, 39] (by decide)),(m.upC 7 0 [3, 23, 39] (by decide))⟩,⟨(m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)),(m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)),(m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))⟩,⟨(m.upC 7 1 [5, 23, 39] (by decide)),(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))⟩⟩,⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)),(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩,⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 0 [9, 10, 0] (by decide)),(m.upC 8 0 [9, 12, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 8 0 [10, 12, 0] (by decide)),(m.upC 8 1 [9, 10, 0] (by decide))⟩,⟨(m.upC 8 1 [9, 12, 0] (by decide)),(m.upC 8 1 [10, 12, 0] (by decide))⟩⟩,⟨⟨(m.upC 8 1 [10, 0, 40] (by decide)),(m.upC 8 1 [12, 0, 24] (by decide))⟩,⟨(m.upC 8 1 [12, 0, 40] (by decide)),⟨(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide)),(m.sepC 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),(m.upC 9 0 [11, 13, 25] (by decide))⟩⟩,⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 25, 41] (by decide))⟩,⟨(m.upC 9 0 [13, 1, 25] (by decide)),⟨(m.upC 9 0 [13, 25, 41] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)),(m.upC 9 1 [8, 11, 13] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 25] (by decide)),(m.upC 9 1 [8, 13, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)),(m.upC 9 1 [11, 13, 41] (by decide))⟩,⟨(m.upC 9 1 [13, 1, 25] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 9 1 [13, 25, 41] (by decide)),(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))⟩,⟨(m.sepC 10 (by decide)),(m.upC 10 0 [11, 14, 42] (by decide))⟩⟩,⟨⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 26] (by decide))⟩,⟨(m.upC 10 1 [11, 14, 26] (by decide)),⟨(m.upC 10 1 [11, 26, 42] (by decide)),(m.upC 10 1 [8, 14, 26] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 10 1 [8, 26, 42] (by decide)),(m.upC 10 1 [14, 26, 42] (by decide))⟩,⟨(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)),(m.sepC 11 (by decide))⟩⟩,⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)),(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩,⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)),⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩,⟨(m.upC 11 1 [10, 15, 27] (by decide)),(m.upC 11 1 [10, 3, 43] (by decide))⟩⟩,⟨⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨⟨(m.sepC 12 (by decide)),(m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))⟩,⟨(m.lowC 12 0 [13, 8, 4, 28, 44] (by decide)),(m.upC 12 1 [13, 14, 8] (by decide))⟩⟩,⟨⟨(m.upC 12 1 [13, 14, 28] (by decide)),(m.upC 12 1 [13, 8, 28] (by decide))⟩,⟨(m.upC 12 1 [13, 28, 44] (by decide)),(m.upC 12 1 [14, 8, 44] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩,⟨(m.upC 13 1 [12, 15, 45] (by decide)),(m.upC 13 1 [12, 9, 5] (by decide))⟩⟩,⟨⟨(m.upC 13 1 [12, 5, 45] (by decide)),(m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))⟩,⟨(m.lowC 13 1 [12, 15, 9, 29, 45] (by decide)),⟨(m.lowC 13 1 [12, 15, 5, 29, 45] (by decide)),(m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)),(m.sepC 14 (by decide))⟩,⟨(m.lowC 14 0 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 10, 30, 46] (by decide)),(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)),⟨(m.lowC 14 0 [12, 10, 6, 30, 46] (by decide)),(m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)),(m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))⟩⟩,⟨⟨(m.sepC 15 (by decide)),(m.upC 15 0 [14, 11, 7] (by decide))⟩,⟨(m.upC 15 0 [14, 11, 47] (by decide)),⟨(m.upC 15 0 [14, 7, 47] (by decide)),(m.upC 15 0 [11, 7, 47] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 15 1 [14, 13, 7] (by decide)),(m.upC 15 1 [14, 13, 31] (by decide))⟩,⟨(m.upC 15 1 [14, 13, 47] (by decide)),(m.upC 15 1 [14, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [14, 31, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩,⟨(m.upC 15 1 [13, 11, 31] (by decide)),(m.upC 15 1 [13, 11, 47] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)),(m.upC 15 1 [13, 7, 47] (by decide))⟩,⟨(m.upC 15 1 [13, 31, 47] (by decide)),(m.upC 15 1 [11, 7, 31] (by decide))⟩⟩,⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)),(m.upC 15 1 [7, 31, 47] (by decide))⟩,⟨(m.upC 16 1 [17, 18, 0] (by decide)),⟨(m.upC 16 1 [17, 20, 0] (by decide)),(m.upC 16 1 [18, 20, 0] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.sepC 17 (by decide))⟩,⟨(m.upC 17 0 [16, 19, 25] (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩,⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)),(m.upC 17 0 [19, 21, 49] (by decide))⟩,⟨(m.upC 17 0 [19, 25, 1] (by decide)),⟨(m.upC 17 0 [19, 25, 49] (by decide)),(m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)),(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))⟩,⟨(m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)),(m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))⟩⟩,⟨⟨(m.sepC 18 (by decide)),(m.upC 18 0 [19, 16, 22] (by decide))⟩,⟨(m.upC 18 0 [19, 22, 50] (by decide)),⟨(m.upC 18 1 [16, 22, 26] (by decide)),(m.upC 18 1 [16, 26, 50] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 18 1 [22, 26, 50] (by decide)),(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩,⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)),(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩,⟨⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)),(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩,⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)),(m.sepC 20 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 20 0 [21, 22, 16] (by decide)),(m.upC 20 0 [21, 22, 28] (by decide))⟩,⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)),(m.upC 20 1 [21, 22, 28] (by decide))⟩⟩,⟨⟨(m.upC 20 1 [21, 16, 28] (by decide)),(m.upC 20 1 [21, 28, 52] (by decide))⟩,⟨(m.upC 20 1 [22, 16, 28] (by decide)),⟨(m.upC 20 1 [22, 28, 52] (by decide)),(m.upC 20 1 [16, 28, 52] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩,⟨(m.upC 21 0 [20, 5, 53] (by decide)),(m.upC 21 0 [23, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩,⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)),⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)),(m.upC 21 1 [20, 23, 5] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 53] (by decide)),(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩⟩,⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)),(m.sepC 22 (by decide))⟩,⟨(m.upC 22 0 [20, 18, 30] (by decide)),⟨(m.upC 22 0 [20, 18, 54] (by decide)),(m.upC 22 0 [18, 30, 54] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 22 0 [18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩,⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩,⟨(m.upC 22 1 [23, 20, 18] (by decide)),⟨(m.upC 22 1 [23, 20, 6] (by decide)),(m.upC 22 1 [23, 20, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩,⟨(m.upC 22 1 [18, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))⟩⟩,⟨⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)),(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))⟩,⟨(m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)),⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 19] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 23 0 [22, 21, 7] (by decide)),(m.upC 23 0 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 0 [22, 19, 7] (by decide)),(m.upC 23 0 [22, 19, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 0 [22, 7, 55] (by decide)),(m.upC 23 0 [21, 19, 7] (by decide))⟩,⟨(m.upC 23 0 [21, 19, 55] (by decide)),⟨(m.upC 23 0 [21, 7, 55] (by decide)),(m.upC 23 0 [19, 7, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 1 [22, 21, 31] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩,⟨(m.upC 23 1 [22, 31, 7] (by decide)),(m.upC 23 1 [22, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)),(m.upC 23 1 [21, 31, 55] (by decide))⟩,⟨(m.upC 23 1 [31, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)),(m.sepC 24 (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 16, 56] (by decide)),(m.upC 24 0 [25, 8, 56] (by decide))⟩⟩,⟨⟨(m.upC 24 1 [25, 26, 56] (by decide)),(m.upC 24 1 [25, 28, 56] (by decide))⟩,⟨(m.upC 24 1 [26, 28, 56] (by decide)),(m.upC 24 1 [26, 16, 56] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 24 1 [26, 8, 56] (by decide)),(m.upC 24 1 [28, 16, 56] (by decide))⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),(m.sepC 25 (by decide))⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩,⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),(m.upC 25 1 [27, 17, 9] (by decide))⟩,⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)),(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩,⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩,⟨(m.sepC 26 (by decide)),⟨(m.upC 26 1 [24, 18, 10] (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩,⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)),(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩⟩,⟨⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩,⟨(m.upC 27 0 [25, 19, 11] (by decide)),⟨(m.upC 27 0 [25, 19, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨⟨(m.upC 27 0 [19, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 31] (by decide))⟩,⟨(m.upC 27 1 [26, 31, 11] (by decide)),(m.upC 27 1 [26, 31, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 1 [26, 11, 59] (by decide)),(m.upC 27 1 [25, 31, 59] (by decide))⟩,⟨(m.upC 27 1 [31, 11, 59] (by decide)),(m.sepC 28 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 28 0 [29, 30, 24, 20, 60] (by decide)),(m.upC 28 1 [30, 20, 12] (by decide))⟩,⟨(m.upC 28 1 [24, 20, 12] (by decide)),(m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))⟩⟩,⟨⟨(m.lowC 28 1 [29, 30, 24, 20, 60] (by decide)),(m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))⟩,⟨(m.lowC 28 1 [29, 30, 20, 12, 60] (by decide)),⟨(m.lowC 28 1 [29, 24, 20, 12, 60] (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 29 0 [28, 25, 21] (by decide)),(m.upC 29 0 [28, 21, 61] (by decide))⟩,⟨(m.upC 29 0 [25, 21, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨⟨(m.upC 30 0 [28, 22, 62] (by decide)),(m.upC 30 0 [22, 14, 62] (by decide))⟩,⟨(m.lowC 30 0 [31, 28, 26, 22, 14] (by decide)),⟨(m.upC 30 1 [31, 28, 26] (by decide)),(m.upC 30 1 [31, 28, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 30 1 [31, 28, 14] (by decide)),(m.upC 30 1 [31, 28, 62] (by decide))⟩,⟨(m.upC 30 1 [31, 26, 22] (by decide)),(m.upC 30 1 [31, 26, 14] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)),(m.upC 30 1 [31, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [31, 14, 62] (by decide)),⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 22, 62] (by decide)),(m.upC 30 1 [28, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [26, 22, 14] (by decide)),(m.upC 30 1 [26, 22, 62] (by decide))⟩,⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.sepC 31 (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 31 1 [27, 23, 15] (by decide)),(m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))⟩,⟨(m.lowC 31 1 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨⟨(m.lowC 31 1 [30, 29, 23, 15, 63] (by decide)),(m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))⟩,⟨(m.lowC 31 1 [29, 27, 23, 15, 63] (by decide)),⟨(m.sepC 33 (by decide)),(m.upC 33 0 [35, 49, 1] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 33 0 [37, 41, 49] (by decide)),(m.upC 33 0 [41, 49, 1] (by decide))⟩,⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))⟩⟩,⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)),(m.upC 33 1 [35, 49, 1] (by decide))⟩,⟨(m.upC 33 1 [37, 41, 49] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 33 1 [41, 49, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩,⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)),(m.pinC 34 0 (by decide))⟩⟩,⟨⟨(m.pinC 34 1 (by decide)),(m.upC 34 0 [35, 2] (by decide))⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨⟨(m.upC 34 1 [35, 38] (by decide)),(m.upC 34 1 [35, 42] (by decide))⟩,⟨(m.upC 34 1 [35, 2] (by decide)),(m.upC 34 1 [38, 42] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [38, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩,⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩,⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 39, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 0 [34, 51, 3] (by decide))⟩,⟨(m.upC 35 1 [34, 33, 39] (by decide)),⟨(m.upC 35 1 [34, 33, 43] (by decide)),(m.upC 35 1 [34, 33, 51] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 35 1 [34, 33, 3] (by decide)),(m.upC 35 1 [34, 39, 43] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 51] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),(m.upC 35 1 [34, 51, 3] (by decide))⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 36 0 [37, 4] (by decide)),(m.upC 36 0 [44, 4] (by decide))⟩,⟨(m.upC 36 0 [52, 4] (by decide)),(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.upC 36 1 [37, 38] (by decide)),(m.upC 36 1 [37, 44] (by decide))⟩,⟨(m.upC 36 1 [37, 52] (by decide)),⟨(m.upC 36 1 [37, 4] (by decide)),(m.upC 36 1 [38, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨⟨(m.upC 36 1 [44, 52] (by decide)),(m.upC 36 1 [44, 4] (by decide))⟩,⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩,⟨⟨(m.sepC 37 (by decide)),(m.upC 37 0 [36, 39, 33] (by decide))⟩,⟨(m.upC 37 0 [36, 39, 45] (by decide)),(m.upC 37 0 [36, 39, 5] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 37 0 [36, 33, 45] (by decide)),(m.upC 37 0 [36, 45, 53] (by decide))⟩,⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 45] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 39, 53] (by decide)),(m.upC 37 1 [36, 39, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 45, 5] (by decide))⟩,⟨(m.upC 37 1 [36, 53, 5] (by decide)),(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩,⟨⟨(m.sepC 38 (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩,⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 38 1 [39, 36, 34] (by decide)),(m.upC 38 1 [36, 34, 46] (by decide))⟩,⟨(m.upC 38 1 [36, 34, 54] (by decide)),(m.upC 38 1 [36, 34, 6] (by decide))⟩⟩,⟨⟨(m.sepC 39 (by decide)),(m.upC 39 0 [37, 47, 55] (by decide))⟩,⟨(m.upC 39 0 [37, 47, 7] (by decide)),⟨(m.upC 39 0 [35, 47, 55] (by decide)),(m.upC 39 0 [47, 55, 7] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨⟨(m.lowC 39 0 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [37, 35, 47] (by decide)),(m.upC 39 1 [37, 35, 55] (by decide))⟩⟩,⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [37, 55, 7] (by decide))⟩,⟨(m.upC 39 1 [35, 47, 55] (by decide)),(m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)),(m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))⟩,⟨(m.lowC 39 1 [38, 37, 35, 55, 7] (by decide)),(m.upC 40 0 [41, 42, 56] (by decide))⟩⟩,⟨⟨(m.upC 40 0 [41, 44, 56] (by decide)),(m.upC 40 0 [41, 56, 8] (by decide))⟩,⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩,⟨(m.sepC 41 (by decide)),(m.upC 41 0 [43, 45, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [43, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)),⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.upC 41 1 [40, 43, 9] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 41 1 [40, 45, 33] (by decide)),(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩,⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.sepC 42 (by decide)),(m.upC 42 0 [43, 46, 34] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)),(m.upC 42 1 [43, 40, 34] (by decide))⟩,⟨(m.upC 42 1 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 34, 58] (by decide))⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),(m.upC 42 1 [40, 46, 34] (by decide))⟩,⟨(m.upC 42 1 [40, 34, 10] (by decide)),(m.upC 42 1 [46, 34, 10] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)),(m.sepC 43 (by decide))⟩,⟨(m.upC 43 0 [42, 41, 47] (by decide)),(m.upC 43 0 [42, 41, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 0 [42, 47, 59] (by decide)),(m.upC 43 0 [42, 47, 11] (by decide))⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 47, 59] (by decide)),(m.upC 43 0 [41, 47, 11] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩,⟨(m.upC 43 0 [47, 35, 59] (by decide)),(m.upC 43 0 [47, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩,⟨(m.upC 43 1 [42, 41, 59] (by decide)),⟨(m.upC 43 1 [42, 41, 11] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩,⟨(m.upC 43 1 [41, 47, 35] (by decide)),(m.upC 43 1 [41, 47, 59] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)),(m.upC 43 1 [41, 35, 59] (by decide))⟩,⟨(m.upC 43 1 [41, 59, 11] (by decide)),⟨(m.upC 43 1 [47, 35, 59] (by decide)),(m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩,⟨(m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)),(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩,⟨⟨(m.lowC 43 1 [42, 47, 35, 59, 11] (by decide)),(m.sepC 44 (by decide))⟩,⟨(m.upC 44 0 [45, 46, 36] (by decide)),⟨(m.upC 44 0 [45, 36, 12] (by decide)),(m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 40, 36] (by decide))⟩,⟨(m.upC 44 1 [45, 36, 12] (by decide)),(m.upC 44 1 [46, 40, 36] (by decide))⟩⟩,⟨⟨(m.upC 44 1 [46, 36, 12] (by decide)),(m.upC 44 1 [40, 36, 12] (by decide))⟩,⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),⟨(m.sepC 45 (by decide)),(m.upC 45 0 [44, 47, 41] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 45 0 [44, 47, 61] (by decide)),(m.upC 45 0 [44, 41, 61] (by decide))⟩,⟨(m.upC 45 0 [47, 41, 61] (by decide)),(m.upC 45 0 [47, 37, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 0 [47, 61, 13] (by decide)),(m.upC 45 0 [41, 37, 61] (by decide))⟩,⟨(m.upC 45 0 [41, 61, 13] (by decide)),⟨(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)),(m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 61] (by decide))⟩,⟨(m.upC 45 1 [44, 47, 13] (by decide)),(m.upC 45 1 [44, 41, 61] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [44, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [47, 41, 61] (by decide)),⟨(m.upC 45 1 [47, 41, 13] (by decide)),(m.upC 45 1 [47, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [47, 61, 13] (by decide))⟩,⟨(m.upC 45 1 [41, 37, 61] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)),(m.upC 45 1 [37, 61, 13] (by decide))⟩,⟨(m.sepC 46 (by decide)),(m.upC 46 0 [47, 44, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 46 0 [47, 44, 14] (by decide)),(m.upC 46 0 [47, 42, 62] (by decide))⟩,⟨(m.upC 46 0 [47, 42, 14] (by decide)),(m.upC 46 0 [47, 62, 14] (by decide))⟩⟩,⟨⟨(m.upC 46 0 [44, 62, 14] (by decide)),(m.upC 46 0 [42, 62, 14] (by decide))⟩,⟨(m.upC 46 1 [47, 44, 62] (by decide)),⟨(m.upC 46 1 [47, 44, 14] (by decide)),(m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),(m.upC 46 1 [44, 62, 14] (by decide))⟩,⟨(m.lowC 46 1 [47, 44, 42, 38, 62] (by decide)),(m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))⟩⟩,⟨⟨(m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)),(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))⟩,⟨(m.sepC 47 (by decide)),⟨(m.upC 47 0 [46, 45, 43] (by decide)),(m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))⟩,⟨(m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 43, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)),(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩,⟨(m.upC 48 0 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨⟨(m.upC 48 1 [49, 52, 56] (by decide)),(m.upC 48 1 [49, 56, 16] (by decide))⟩,⟨(m.upC 48 1 [50, 52, 56] (by decide)),(m.sepC 49 (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩,⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)),(m.upC 49 1 [48, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide)),(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 49 1 [48, 51, 57, 33, 17] (by decide)),(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))⟩,⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)),(m.upC 50 0 [51, 54, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 0 [51, 34, 18] (by decide)),(m.upC 50 0 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 0 [54, 34, 18] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩,⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),(m.sepC 51 (by decide))⟩⟩,⟨⟨(m.upC 51 0 [50, 49, 19] (by decide)),(m.upC 51 0 [50, 55, 19] (by decide))⟩,⟨(m.upC 51 0 [50, 59, 19] (by decide)),⟨(m.upC 51 0 [49, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 19] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)),(m.upC 51 0 [49, 35, 19] (by decide))⟩,⟨(m.upC 51 0 [55, 59, 19] (by decide)),(m.upC 51 0 [55, 35, 19] (by decide))⟩⟩,⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)),(m.upC 51 1 [50, 49, 55] (by decide))⟩,⟨(m.upC 51 1 [50, 49, 59] (by decide)),(m.upC 51 1 [50, 55, 59] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),(m.upC 51 1 [55, 59, 35] (by decide))⟩⟩,⟨⟨(m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)),(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩,⟨(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide)),⟨(m.sepC 52 (by decide)),(m.upC 52 0 [53, 54, 36] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 52 0 [53, 36, 20] (by decide)),(m.upC 52 0 [54, 36, 20] (by decide))⟩,⟨(m.upC 52 1 [53, 54, 36] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 60, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),⟨(m.upC 52 1 [48, 36, 20] (by decide)),(m.upC 52 1 [60, 36, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),(m.sepC 53 (by decide))⟩,⟨(m.upC 53 0 [52, 55, 49] (by decide)),(m.upC 53 0 [52, 55, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [52, 55, 21] (by decide)),(m.upC 53 0 [52, 49, 21] (by decide))⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 37] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨⟨(m.upC 53 0 [55, 49, 21] (by decide)),(m.upC 53 0 [55, 61, 37] (by decide))⟩,⟨(m.upC 53 0 [55, 61, 21] (by decide)),(m.upC 53 0 [55, 37, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩,⟨(m.upC 53 0 [49, 37, 21] (by decide)),(m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [52, 55, 49] (by decide)),(m.upC 53 1 [52, 55, 61] (by decide))⟩,⟨(m.upC 53 1 [52, 49, 61] (by decide)),(m.upC 53 1 [55, 49, 61] (by decide))⟩⟩,⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),(m.upC 53 1 [55, 49, 21] (by decide))⟩,⟨(m.upC 53 1 [55, 61, 37] (by decide)),⟨(m.upC 53 1 [55, 61, 21] (by decide)),(m.upC 53 1 [55, 37, 21] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 53 1 [49, 61, 37] (by decide)),(m.upC 53 1 [49, 37, 21] (by decide))⟩,⟨(m.upC 53 1 [61, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))⟩⟩,⟨⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩,⟨(m.sepC 54 (by decide)),⟨(m.upC 54 0 [55, 52, 62] (by decide)),(m.upC 54 0 [55, 50, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩,⟨⟨(m.upC 54 1 [55, 52, 50] (by decide)),(m.upC 54 1 [55, 52, 62] (by decide))⟩,⟨(m.upC 54 1 [55, 52, 22] (by decide)),⟨(m.upC 54 1 [55, 50, 62] (by decide)),(m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),(m.sepC 55 (by decide))⟩,⟨(m.upC 55 0 [54, 53, 51] (by decide)),(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩,⟨⟨⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))⟩,⟨(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)),(m.upC 55 1 [54, 39, 23] (by decide))⟩⟩,⟨⟨(m.upC 55 1 [53, 39, 23] (by decide)),(m.upC 55 1 [51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)),⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)),(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))⟩,⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨⟨(m.upC 56 0 [57, 58] (by decide)),(m.upC 56 0 [57, 60] (by decide))⟩,⟨(m.upC 56 0 [57, 24] (by decide)),⟨(m.upC 56 0 [58, 60] (by decide)),(m.upC 56 0 [58, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩,⟨(m.upC 56 0 [60, 48] (by decide)),(m.upC 56 0 [60, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 0 [60, 24] (by decide)),(m.upC 56 0 [48, 40] (by decide))⟩,⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨⟨(m.upC 56 1 [57, 60] (by decide)),(m.upC 56 1 [57, 48] (by decide))⟩,⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),(m.upC 56 1 [58, 48] (by decide))⟩,⟨(m.upC 56 1 [58, 40] (by decide)),(m.upC 56 1 [58, 24] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 56 1 [60, 48] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [48, 24] (by decide)),(m.upC 56 1 [40, 24] (by decide))⟩,⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 57 0 [56, 59, 49] (by decide)),(m.upC 57 0 [56, 59, 41] (by decide))⟩,⟨(m.upC 57 0 [56, 59, 25] (by decide)),(m.upC 57 0 [56, 61, 49] (by decide))⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩,⟨(m.upC 57 0 [56, 49, 41] (by decide)),⟨(m.upC 57 0 [56, 49, 25] (by decide)),(m.upC 57 0 [56, 41, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 61] (by decide)),(m.upC 57 1 [56, 59, 49] (by decide))⟩,⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨⟨(m.upC 57 1 [56, 61, 49] (by decide)),(m.upC 57 1 [56, 61, 41] (by decide))⟩,⟨(m.upC 57 1 [56, 61, 25] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.upC 57 1 [56, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨⟨(m.upC 57 1 [56, 41, 25] (by decide)),(m.sepC 58 (by decide))⟩,⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [56, 62, 50] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),(m.upC 58 1 [59, 56, 42] (by decide))⟩,⟨(m.upC 58 1 [59, 56, 26] (by decide)),(m.upC 58 1 [56, 62, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩,⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.upC 59 0 [63, 51, 43] (by decide)),(m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))⟩,⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)),(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)),⟨(m.upC 59 1 [58, 51, 43] (by decide)),(m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩,⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)),(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩,⟨(m.sepC 60 (by decide)),⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 0 [61, 56, 28] (by decide))⟩,⟨(m.upC 60 0 [62, 56, 52] (by decide)),(m.upC 60 0 [62, 56, 44] (by decide))⟩⟩,⟨⟨(m.upC 60 0 [62, 56, 28] (by decide)),(m.upC 60 1 [61, 62, 56] (by decide))⟩,⟨(m.upC 60 1 [61, 56, 52] (by decide)),⟨(m.upC 60 1 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 60 1 [62, 56, 52] (by decide)),(m.upC 60 1 [62, 56, 44] (by decide))⟩,⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨⟨(m.upC 60 1 [56, 44, 28] (by decide)),(m.sepC 61 (by decide))⟩,⟨(m.upC 61 0 [63, 53, 45] (by decide)),⟨(m.lowC 61 0 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))⟩,⟨(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide)),(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩,⟨⟨(m.lowC 61 1 [60, 63, 57, 53, 45] (by decide)),(m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))⟩,⟨(m.lowC 61 1 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 1 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)),(m.sepC 62 (by decide))⟩,⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩,⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨⟨(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide)),(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))⟩,⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 47] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩,⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),(m.upC 63 0 [62, 55, 47] (by decide))⟩,⟨(m.upC 63 0 [61, 59, 55] (by decide)),(m.upC 63 0 [61, 59, 47] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 47] (by decide)),(m.upC 63 0 [59, 55, 47] (by decide))⟩,⟨(m.bitC 0 0 (by decide)),⟨(m.conC 0 (by decide)),(m.bitC 0 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.conC 1 (by decide)),(m.bitC 0 2 (by decide))⟩,⟨(m.conC 2 (by decide)),(m.bitC 0 3 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 0 5 (by decide))⟩,⟨(m.conC 5 (by decide)),⟨(m.conC 7 (by decide)),(m.conC 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.conC 11 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 6 5 (by decide)),(m.bitC 7 0 (by decide))⟩,⟨(m.bitC 7 1 (by decide)),⟨(m.bitC 7 2 (by decide)),(m.bitC 7 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨⟨(m.bitC 7 4 (by decide)),(m.bitC 9 0 (by decide))⟩,⟨(m.bitC 9 3 (by decide)),(m.bitC 9 5 (by decide))⟩⟩,⟨⟨(m.bitC 10 3 (by decide)),(m.bitC 11 0 (by decide))⟩,⟨(m.bitC 11 1 (by decide)),(m.bitC 11 2 (by decide))⟩⟩⟩,⟨⟨⟨(m.bitC 11 4 (by decide)),(m.bitC 11 5 (by decide))⟩,⟨(m.bitC 12 3 (by decide)),(m.bitC 12 5 (by decide))⟩⟩,⟨⟨(m.bitC 14 0 (by decide)),(m.bitC 14 2 (by decide))⟩,⟨(m.bitC 14 3 (by decide)),⟨(m.bitC 14 4 (by decide)),(m.bitC 14 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 19 0 (by decide)),(m.bitC 19 1 (by decide))⟩,⟨(m.bitC 19 2 (by decide)),(m.bitC 19 3 (by decide))⟩⟩,⟨⟨(m.bitC 19 4 (by decide)),(m.bitC 19 5 (by decide))⟩,⟨(m.bitC 20 2 (by decide)),⟨(m.bitC 21 0 (by decide)),(m.bitC 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩,⟨(m.bitC 21 4 (by decide)),(m.bitC 21 5 (by decide))⟩⟩,⟨⟨(m.bitC 22 0 (by decide)),(m.bitC 22 1 (by decide))⟩,⟨(m.bitC 22 3 (by decide)),⟨(m.bitC 22 4 (by decide)),(m.bitC 25 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨⟨(m.bitC 25 1 (by decide)),(m.bitC 25 2 (by decide))⟩,⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨⟨(m.bitC 25 5 (by decide)),(m.bitC 28 0 (by decide))⟩,⟨(m.bitC 30 2 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.conC 11 (by decide)),(m.bitC 33 2 (by decide))⟩,⟨(m.bitC 33 5 (by decide)),(m.bitC 34 0 (by decide))⟩⟩,⟨⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩,⟨(m.bitC 34 3 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 36 1 (by decide)),(m.bitC 36 2 (by decide))⟩,⟨(m.bitC 36 3 (by decide)),(m.bitC 36 5 (by decide))⟩⟩,⟨⟨(m.bitC 39 0 (by decide)),(m.bitC 39 1 (by decide))⟩,⟨(m.bitC 39 2 (by decide)),⟨(m.bitC 41 1 (by decide)),(m.bitC 41 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 4 (by decide)),(m.bitC 41 5 (by decide))⟩,⟨(m.bitC 42 0 (by decide)),(m.bitC 42 2 (by decide))⟩⟩,⟨⟨(m.bitC 42 4 (by decide)),(m.bitC 43 0 (by decide))⟩,⟨(m.bitC 44 0 (by decide)),⟨(m.bitC 44 4 (by decide)),(m.bitC 45 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨⟨(m.bitC 45 3 (by decide)),(m.bitC 47 0 (by decide))⟩,⟨(m.bitC 47 1 (by decide)),(m.bitC 47 2 (by decide))⟩⟩,⟨⟨(m.bitC 47 4 (by decide)),(m.conC 10 (by decide))⟩,⟨(m.bitC 47 5 (by decide)),⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 49 3 (by decide)),(m.bitC 49 5 (by decide))⟩,⟨(m.bitC 54 1 (by decide)),(m.bitC 54 2 (by decide))⟩⟩,⟨⟨(m.conC 3 (by decide)),(m.bitC 54 5 (by decide))⟩,⟨(m.bitC 55 0 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.bitC 55 3 (by decide)),(m.conC 9 (by decide))⟩,⟨(m.bitC 55 5 (by decide)),(m.conC 2 (by decide))⟩⟩,⟨⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩,⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 4 (by decide)),(m.bitC 59 5 (by decide))⟩,⟨(m.conC 0 (by decide)),(m.conC 1 (by decide))⟩⟩,⟨⟨(m.bitC 61 0 (by decide)),(m.bitC 61 1 (by decide))⟩,⟨(m.conC 7 (by decide)),⟨(m.bitC 61 2 (by decide)),(m.bitC 61 3 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨⟨(m.bitC 61 4 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩,⟨⟨(m.bitC 62 1 (by decide)),(m.bitC 62 2 (by decide))⟩,⟨(m.bitC 62 3 (by decide)),(m.bitC 62 5 (by decide))⟩⟩⟩,⟨⟨⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩,⟨(m.pairC 2 0 4 0 (by decide)),(m.pairC 2 0 4 1 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 4 0 (by decide)),(m.pairC 2 0 7 0 (by decide))⟩,⟨(m.pairC 2 1 7 0 (by decide)),⟨(m.pairC 2 0 11 0 (by decide)),(m.pairC 2 1 11 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 2 0 14 0 (by decide)),(m.pairC 2 1 14 0 (by decide))⟩,⟨(m.pairC 2 0 22 0 (by decide)),(m.pairC 2 1 22 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 0 38 0 (by decide)),(m.pairC 2 0 38 1 (by decide))⟩,⟨(m.pairC 2 1 38 0 (by decide)),⟨(m.pairC 2 1 38 1 (by decide)),(m.pairC 2 0 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 2 1 41 0 (by decide)),(m.pairC 2 0 47 0 (by decide))⟩,⟨(m.pairC 2 1 47 0 (by decide)),(m.pairC 2 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 2 1 49 0 (by decide)),(m.pairC 2 0 55 0 (by decide))⟩,⟨(m.pairC 2 1 55 0 (by decide)),⟨(m.pairC 2 0 59 0 (by decide)),(m.pairC 2 1 59 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 2 1 61 0 (by decide))⟩,⟨(m.pairC 2 0 62 0 (by decide)),(m.pairC 2 1 62 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 7 0 (by decide)),(m.pairC 4 0 11 0 (by decide))⟩,⟨(m.pairC 4 1 11 0 (by decide)),(m.pairC 4 0 14 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),(m.pairC 4 0 22 0 (by decide))⟩,⟨(m.pairC 4 1 22 0 (by decide)),(m.pairC 4 0 38 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 38 1 (by decide)),(m.pairC 4 1 38 0 (by decide))⟩,⟨(m.pairC 4 1 38 1 (by decide)),⟨(m.pairC 4 0 41 0 (by decide)),(m.pairC 4 1 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 4 0 47 0 (by decide)),(m.pairC 4 1 47 0 (by decide))⟩,⟨(m.pairC 4 0 49 0 (by decide)),(m.pairC 4 1 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 1 55 0 (by decide))⟩,⟨(m.pairC 4 0 59 0 (by decide)),⟨(m.pairC 4 1 59 0 (by decide)),(m.pairC 4 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 61 0 (by decide)),(m.pairC 4 0 62 0 (by decide))⟩,⟨(m.pairC 4 1 62 0 (by decide)),(m.pairC 7 0 11 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 14 0 (by decide)),(m.pairC 7 0 22 0 (by decide))⟩,⟨(m.pairC 7 0 38 0 (by decide)),⟨(m.pairC 7 0 38 1 (by decide)),(m.pairC 7 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨⟨(m.pairC 7 0 47 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 7 0 55 0 (by decide)),(m.pairC 7 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 61 0 (by decide)),(m.pairC 7 0 62 0 (by decide))⟩,⟨(m.pairC 11 0 14 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(m.pairC 11 0 38 0 (by decide)),(m.pairC 11 0 38 1 (by decide))⟩,⟨(m.pairC 11 0 41 0 (by decide)),(m.pairC 11 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 11 0 49 0 (by decide)),(m.pairC 11 0 55 0 (by decide))⟩,⟨(m.pairC 11 0 59 0 (by decide)),⟨(m.pairC 11 0 61 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 38 0 (by decide))⟩,⟨(m.pairC 14 0 38 1 (by decide)),(m.pairC 14 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 14 0 47 0 (by decide)),(m.pairC 14 0 49 0 (by decide))⟩,⟨(m.pairC 14 0 55 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),(m.pairC 22 0 38 0 (by decide))⟩,⟨(m.pairC 22 0 38 1 (by decide)),(m.pairC 22 0 41 0 (by decide))⟩⟩,⟨⟨(m.pairC 22 0 47 0 (by decide)),(m.pairC 22 0 49 0 (by decide))⟩,⟨(m.pairC 22 0 55 0 (by decide)),⟨(m.pairC 22 0 59 0 (by decide)),(m.pairC 22 0 61 0 (by decide))⟩⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨⟨(m.pairC 22 0 62 0 (by decide)),(m.pairC 38 0 41 0 (by decide))⟩,⟨(m.pairC 38 1 41 0 (by decide)),(m.pairC 38 0 47 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 1 47 0 (by decide)),(m.pairC 38 0 49 0 (by decide))⟩,⟨(m.pairC 38 1 49 0 (by decide)),⟨(m.pairC 38 0 55 0 (by decide)),(m.pairC 38 1 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 1 59 0 (by decide))⟩,⟨(m.pairC 38 0 61 0 (by decide)),(m.pairC 38 1 61 0 (by decide))⟩⟩,⟨⟨(m.pairC 38 0 62 0 (by decide)),(m.pairC 38 1 62 0 (by decide))⟩,⟨(m.pairC 41 0 47 0 (by decide)),⟨(m.pairC 41 0 49 0 (by decide)),(m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨(m.pairC 41 0 59 0 (by decide)),(m.pairC 41 0 61 0 (by decide))⟩,⟨(m.pairC 41 0 62 0 (by decide)),(m.pairC 47 0 49 0 (by decide))⟩⟩,⟨⟨(m.pairC 47 0 55 0 (by decide)),(m.pairC 47 0 59 0 (by decide))⟩,⟨(m.pairC 47 0 61 0 (by decide)),⟨(m.pairC 47 0 62 0 (by decide)),(m.pairC 49 0 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 49 0 59 0 (by decide)),(m.pairC 49 0 61 0 (by decide))⟩,⟨(m.pairC 49 0 62 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 55 0 62 0 (by decide))⟩,⟨(m.pairC 59 0 61 0 (by decide)),⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,2952957953,5100507138,9395474435,5100638212,36243148805,37316890630,39464374279,43759341576,39464439817,43759407114,39464570891,43759538188,43759800333,46181904453647,46182978195472,81369497767953,151738241945618,310099059052563,362875617185813,327692318838807,362876690927640,362878838411289,433247582588954,433251877556251,50583172648990,59379265671199,59379802542112,332092513292321,340888606314530,340889143185443,464034445496356,393666775060517,464035519238182,367281180872743,376077273894952,376077810765865,499224186818602,19596021803,23354118188,27649085485,55572729903,57720213552,53959954481,57720410162,62015377459,62015639604,57718050869,62013018166,230917039886392,178140479787065,230921334984762,230917037920315,459649822396476,477242008440893,512426380529726,442056560644159,477244156055616,512428528144449,512430675628098,477242006474819,512426378563652,28725121093,20669894726,24427991111,28722958408,398961164933269543421546570,55572861003,58794086476,63089053773,55033827406,63089119311,63089512528,63086891089,34536232497912903700563,178141555494996,204530908565589,178141553659990,204529834561623,239718501879896,459650896138329,486040249208922,521224621297755,459650894303324,486039175204957,521223547293790,450852653797471,521227842523232,486039173369953,521223545458786,21745864804,25503961190,29798928488,21206896746,56109797484,59867893870,64162861168,55570829426,32174977212080062009459,208931102888052,477245766996085,490440443531382,543217001664631,477245765030008,490439906529401,472846644777082,490439904563323,208932176760956,204533591281789,490441517404286,486042933760127,486042931925120,490440980271233,490440978436226,481642737930371,244119770468484,230925091967109,244119233466502,244119231500423,525629111111816,543221297156233,512434432610442,525628572143755,244120844341388,239722258862221,244120305373326,525630184984719,552018464051344,521231599505553,552019000922258,525629646016659,516831405510804,552017925083285,31947657366,33021399191,31408623768,33021464729,31947067546,31946543259,31945494684,33020809373,33020285086,33019236511,26577834144,26576785569,22281818274,66311590051,67385331876,65774129317,65773605030,65772556455,67385397416,66311000233,66310475946,66309427371,67384742060,67384217773,67383169198,60941766831,60940718256,56645750961,302267762492004626020765874,274910391472307,266113224183988,266113223659701,266113222611126,274909317206199,274909316681912,274909315633337,257312835670202,257312834621627,257308539654332,556419732115645,547622564827326,547622564303039,547622563254464,556418657849537,556418657325250,556418656276675,538822176313540,538822175264965,538817880297670,279308438048967,266113761120456,266113760596169,279307900653770,279307900129483,560817778692300,547623101763789,547623101239502,547623100190927,560817240772817,560817239724242,543220758712531,543216463745236,279309511921877,274910928015574,274910927491287,274910926442712,279308974526681,279308974002394,279308972953819,560818852565212,556420268658909,556420268134622,556420267086047,560818314645729,560818313597154,552017925607651,552013630640356,4107749085576597734,30507002302834934255472677865918695,2317670402008590994683928187114,3723878398533908715133967536364,35421856170492501987566,290175846307156131593326832,33946116849130403926259,295012731564574974149791989,2525699939344351588941450088695,2476109802223759500190707257592,2476109802223759511185823535354,394127675786517427570020605,309522645737434884140306686,3367337155829698736959615799551,251482546378130106297258241,30506011840789485172599468301488386,311907879299243541086212356,23909610725211147211013,2416152839,4026765577,6174249226,10469216523,36780085517,38390698255,40538181905,44833149203,3490025749,4026896663,7248122137,11543089435,37853958429,38390829343,41612054817,45907022115,120960507810084,129756600832293,116561923903782,116561923379495,402469848453416,411265941475625,411266478346538,402469311058219,402469310533932,411265404080429,411265403556142,391704363136410020340699439,391706724319651455163306288,31289353326164871090481,33650536567599693697330,394124871286943072905269555,33945864629959086248244,191337842970933,200133935993142,186939257491767,472847183614264,481643276636473,468448598135098,481642737668411,235322603573564,508035851194685,516831944216894,503637265715519,2525699939344351588937154498881,2525699939344351588937154597186,101210296644,3050428136091370625695794991429,37635807919851809476935,111947714888,110337102153,110876397898,3733767402735228284338795843915,114094936396,4209126706414113260082641113421,461828554846755158853521743,473913975381508598435877200,494455678061052546466845010,3723878398829110705291095970131,22068380863841420033864592079065428,113021456725,82956423510,102822875479,2971226568764329992252361412952,3050424500902124420003460845915,301056917940763964056211805,3793203039553154290014651683166,291385511383846930658562400,302267613945190947773813091,3268312835528038054057002471781,291386101679666085457367399,79734280553,2941442254491758925938220601706,2535607094701117628934593089899,102823137645,102286266735,113023684976,112486945137,309521760167592166357209458,28042366043830084112756,30551231273664879989113,478750269027835068952154490,484784271504135513069195646,102285480321,696981374102783342633197795423551758406019,3819501137640591749,101211738503,37783490022612003590539,308304126367774272855937421,113022505358,27747218134252147839376,2535609513438380717716632736145,37783417958417406103955,3783299521305122794240196153748,2535592580064073812629827588504,470287788290532664729211292,105505984925,20771653705709708188292620749050272,32616671994013257273761,470277161668759962972721571,67797605706495997883648211980384342439,301058836672367999631790504,309522645683378482124132777,309522645683378482929439146,309522645683343298557350316,102283776429,20771653687573164220604610439745970,309521760131563359674536371,24015571433298488652639064568369588,302266581756288517379789237,3723877189608053071708579172791,70456386216624327301416111297609929144,461828407236833154376339899,3763492480381354750471275680190,309522645521242297663721923,10304702164991478401066422056653252,4169522301286625155102571368902,111948763591,301056475002715806500065737,309522645683343297752043978,309522645611327497235796428,309522645665370692764242381,10304702166201142054406405964435921,3050424501049752422387882791378,37783526058004213338580,102286004694,111950074328,4129922732009881355041239863769,102284038618,81345679835,309522645737421677652578780,2535534550296548722723844035037,25475964356764217491936660864537055,82956292576,2535592580064181927612213367265,3525797111177821447951515521506,37634727005355653272035,114095002085,305886717522469175008498151,2941500292524776632087035253226,112487010795,284125610047548079492993517,299846219936483630902153711,3723878399419406515654096589296,1881880445346907620353327534577,32616672055589132177908,309522645665377284733538805,2466266734841771506305476989431,2535609513438380752900200043001,297430878405763610013012474,3050428136091370625695795515899,3773381483992360453135567819260,24339961177118580650671964993720829,2436495720376259463441191571966,2476107384224474260748643406335]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1373921642162482895693596836663715169100035612494939454315876242351418763799035087304625913041502759555886845274184246123771907039989857881412179601710012210966869247301328397689916965368939065908029874441888823349640338992850473081572280844287254512188534408165216787097857898805325100351266170194937175272577846943235758529450613418764304443489659998740376486065714474377036596861530954949904286325954821592025697703799300020377939637386872486850879710863419264355348573219179309209465295236726925157495060663651242169144333042371201305361175160649402182073002546276890955400652919097699732148503151258063708962923927344799203703251486247052488433292392138108439342684311537629341190736997867889048285303670974954120858594279602407873658517695411300630328949467187044830532427724214729117771699036491714704547479241879327598781317535031310995184056383616921151641188909869972641557284569225908492189641671406279532962015257811288114254232973196364964892898369842232802803994281942379982135460391434664153239830748294458370162804981145483834268323309866775188624897560676239720560282280913280226729898537361864270114672107171569114144048988160608132643859396934078707074421211978103301623631175005832174701737003345543918939013826685558743715730681908551217968067620503033607871896788280043064285001071388768701056797172420582862250274225784321496158392794485926844425813863249293460723691621912166578829959440277936960515155556430752484375937864715437855565907914679419346239942146238198550461680396378315259867851375158980606648309855009472142290509074518064949178838576195762130024852835151866379082324709930852596925034773165122910756925765797370717093246431394552011945952337065738702655481645834326536984611281570520080826613860486486931658132484101502475439496905695562038741989304375296722481676896919120237432081694173211986169825618281147476250935426199033580678376947968279416679572708969665863806417284461478351887747042142301730238648906930844048141705396932110745176702117385728492259647598572685398810399587308397686974004788219576433237733484415372151260116191734813916731465752236550043712272707100503191050181244867687183269169741891015240247093302954262152096427089901915197046531193712601588568752037538156258640838152575638951068579399623444247869527123323804736558321825695013882400539047742538247712611497159069761469461032195346551542113918865357376446493903145639835379073721109399023799019185557708202471655243825152287985658011954353307907409755785904970355817410537519623083032912924204993636419099818642355959602330152654874464077583512870149866329202272586384990324899187088462840775186636865255454927060746187329849880196151829443309956647178144547992394326046841999622226629851961879608970202726869944512447542278822201079296789119299228735753000886389615325722995383616693090065895173547282769680893455983154348600614243845223722924771034201473681618885840561162716991880051879082885706223430959193521744746806487152606072821217124815849751922754907394987674575247508349089276715482175696634131814035490285803075693594411058475761947182492234235213451344260395023609497430170183933366730661408296646350711668090637088233030849103258741917114899084724683962191313147900744445759668736041740147888114867965966341800216675400301566984089825048993536202991595511718537428599355731760071627776059534699345944387497010909433190505441709011991396430974838199050646429547895430790394427307863200806531607970449827940847452961836055303623155489354987612846746646103447411353055188754776659047900449108668098617928105375926071794439714332166366759222284221870846452740556376229490594683136667305621732814092591776959946078592883835932668900181825957936659777540459105562005749874644588310855542600775998805746016148304061651349341221734191948192691485578559922488566296948548907389208252594281061717365875417482868509596798063017376801864295040915132021229584383040352675795811979330220281016300230825423902401344108238831267713914150127873592816195356601166947697392884595158881026780440980388447698806406422503926931711769464054222898471421531106711848637705572318789232327691150615983095091249455981360177526177291823964827340926424207136789119617644284352417585497231976758544842557992839797741536862398724861049315819241353904421490651538482387831363007342987258706967869180864683439864172546338177760173177728824694169872336128218352651385718375849788990060376798367522369558904098296458828054530)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [302259202175839138057359872,114094805505,101209903618,2535609513438380711117683921411,3733781919733707583244231184901,3763492480381408740881655829000,302266581756288516842918409,3050406367162458202950262493707,3733781915305984538622387294732,691534197451538212190534726467527252087311,2535609513438380717717438042640,33650104160455031427602,101212262932,29856974740725743986936139547644437,3793203039553154298817187156502,2357267558304590876233798455835,301058836456195225305223709,301058836456188620449813022,4594126867935236642,24989077542822864908519858592584227,70456386216624323759461067773664432679,309521760131547963826410026,372358007887384040822149676,115170382381,461828554846790351815905839,3050356800613450062417428124208,30992789678531565930422283925426737,3783298311641415349487571767858,30992789678531565876414272769593907,30992789678531565930457468298039860,116242420279,1938453072505124126963317885601132298506809,30506011840789780536677421177147975,479948568225676996370371145,24989077512599129068293976579412558,479958604479581744309408336,400169500385016218778800721,70457359891139638563532955323616924244,110873776725,115168023126,30830520495764186410572067213316699,116242682460,3773381483992360453135567295072,23204007592447390939370031166296673,250276129802157643059630691,1911609144309554032844085170819,30551285376234841641605,2832560357779561272978568680079,2535602258554594675168554422946,25475964356764217491943257934304031,1938453072505124126963317885607733932200744,93546854875506963523355686385528776552471902589786,30506011840789780536712605549761372,30830530399284500837764636974945174,2069054381149924479160080175715860891472791,28558900509164714169720504127624088,7258518535224902367806906787225438625945025783826932863908,3733752895034952956850417570725,10304662541229516724192954207572907,1911609144309572047243131655161,2535602251470738844647758500858,302259497341767518455141371,2535607095586705433272448357372,6277850113385827622745420363929131421940538911541236634621,301058836672297609680688126,4248764971648702732978275488767]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 54797548444315154222768973011993617022690259932715392368701472438517651982921120348478981196142006522688969340940952012668159784689562206576038641511498409272078518477228057906890939338888964087855608736977915128735396031743417073213702169295343579972839039652674643202756075848392196681639366597890644378429888728857590980012873657027063585873403223674236384193696206019649630692433229186180162137740637491639760956871883284987908287439472142094829466982090240149575574242891835154187829204277127986524300716173694369291748360043540978403875214741613842835635902044583493397342963245371347413506251081326842983150220548029132787703482876973616350183305594354809708056385814497656678611810406307187409558843795131172664355321105750961739457709855488011170425867450825171249031416403738840205146017330634677535117906045964052983043308654592331074441584447336058237744311300503843912781667529946220223122071062471480796338121254818038104619196970940167839454769448092471431581566149522802104654505375103690018362627790257897638383786015219059911948784958400318422324092522150574741241996801327734339630303429715470657849200907897523675637051425322392995301026101172769787767217914603261770388130330558215900311068934500884659275011251443521535571252309120171548572765529822729875644951024547770148315862894245834613691217673218426049035291946325442543603832019186089592054855470362356843748233103672478900451162746138508485597498127748235185765389235022612950645546309859507803134467522626277352034993517412230652751810061095310653415499018986167862914926041814760635755148690112480023492388789783416755888838430239220856356354733799755451589269811833570649135735023826242822057649185809516514901807409834107370450677044369198604266472771235202262660689037385923652292861617375288923138578766657349884686382713660175974160204556229699788694711519667431630726721365928393977335023869737354066494423076578320398263129972178085109328041496628223683089779707744274203159937454858022862646957381645752906036162036647349978625390073296902421066878011256480914596017241382026353257471565368660170661054756225915410803268063035493863947959828983342485606377894976416366658699295377057638981285124050730231009231551422167614835947465578572232244234578519849559687058524613642248455944265673944501874328676985086653352273317469612279547692978095980468677685103816058824361195632087558323384462415123324438877290020408443219074779644820973738337819834781097513796618805383374654946870780316052861111716981210050866990930414780246946547758541791142671694281593574028674075015499101793081031093095266686818972159239371058753914293918031620128816852897672789457770884852754889081652415813171992815174888631047310261436551214745628892445238004469678625072718192741369404375288390421433376536473805298472561965213524689363203857474795598103766275386262892446137591650734238959023208598859578390819984752624537894174715144332140109856984943494716394389154280081924831871861907665194351902592472526866204143445381008013640076981657246329236283175454131368)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [30506011848043778176258149627237378,22717170333583424789525594194351107,3783299521304960605267365434373,114097165318,4209150892753042071183292896263,31073919316944844212372974356173833,3733780710070000138491606799370,253228318989209752806616308309103350801,1257898213499594034883698889778,3723877189608053071699988223028,3733781919733707576651456386113,2535573237251032055952574288962,3723878398533908723922275439696,3723878398533908688737902826579,295006385145928715806053461,1911606725867618993227567109206,3109858930269051490465220039770,309522350517419321306485862,3763492480676610742045980365983,13470989573612521290281505942024016437256328388,28558900509164714133691705498047686,2416716485631858351272060949706,2436495720376259463445486867707,115169989923,4248750463800889492696113747236,3773381488715303467134850045221,84567299390,5709671416650001142840271284790201343992960337,11419108685132677014103163234842745337399252307,3060318349957280364977865233748,3367345621852282965716307154261,2535607095586705459660727424343,28883270503974387380156560709915993,2060125676673734074760981288282,3763492480381408725488492254555,111947453788,162184964378319173067663356096038966621,113021064542,3763492480381408776077034001759,301050571450086497807177056,2476177510334501825987165656417,114094019938,113020540259,110873253220,302259497341767517918795109,305885979634683029876970856,28558900526089675536221329599468905,251480184924657298249782634,309522350535497504375313771,24015571418791378817272311907095917,24015403004543193405155310282773870,3723878399419406482655862363503,372366714822651027402134896,309522645737434884140307825,116241765746,24501764877506079494706853300442484,85080896313544063617944993504364598645,309522350535497500080346486,3451278015931227928228014525140914293681924379642008403084073585907065,34831632655246777521531,3050424501049698372594478257533,111949288830,2416744296976998197031158060415,2535573241236033231813224600960,287123632921345234632269049637967238531,680645824944624516937202231289189549872524,23204334447303388507430738125690253,84416120145519756447639098199015986575,84416120135595684984141948115236296084,3723878399124258614864468776343,32470161148251430589849,454574999821002989960435099,29856974723800339718409370964759964,37192743583977506772382,3783299521304906568672933287327,696981374102783361978372380764608531010977,116241962402,101209576867,29938104371886057809117016161916330,299849025120563342383289774,696978714916565619247766071640161929794991,3763492480381354750475570648496,114096772529,3733767409819642805337719969203,2228558062879159615250573432245,301051014244010657772606905,84416120135592052156078966266611766714,696981374021574484519590694426090201552317,2436495720376259463439580763582,19959772940113096557003625862895040,23909826915584906827202,5664944684394251874196858634077866552776070595,33649779844097590302149,85080409535713575534448343484636206534,35420667275173707650504,36601258895891119216074,23909718829193849738700,2476109802223759500190170060237,2505820363166608626787749041614,166172485690399667443894345174160053713,34684040540910610683347,33059484033738884519381,3773371812585659403318149387734,2476113429001218344082526770647,4540129834176255449,23909772878986988361178,32321614270791040505308,256314707179050564649096669,3724005336778040008708384888286,37191554706249824998880,3773395996563116707419159270881,3763492480676610709047746139618,32026394321216353146340,37486702611429177890278,470287197922664710911759848,459410703171527897864082922,680637185043761743939122031412482794526187,30506011840789780536690616122512879,1125473186451626877995780006771354576774523099680019962,33060384698677232178684,3773396000105323967916474635773,1911606726310358863196350617087]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 196105287508726593895096532875927247146299382950396039656189913078820408009252751566230890846402534709508065926954886159076048881319495202697640218411255813389916238305290623748868023837413613692129981170196438946636560398553997300239758875326415912514569938616837506910133552700730360781537818830830056162419867835634786349963143023554379370301770995895798128159181227015067243766166398908321855550278121589541489955394214073133978327146468670702253022089070323331605341875301748522297391320026004410134053035570381032572649363416973433083291313060629285893197879867701294832075818492402401871219937453084236444807480793735934711729112066474219176845347666100254143570561131672122487866379737054523923612718950379669787593936868748644583333084824941186988990072124434950027443820799346258147615852892853490545924411126032238426709758735950883026317690634510786263506052294329577364356630774589049072139438381617319742104258146817463558132852406219672808171774623448297486689484267180040128270334089129120700075276396582359719469661390693712546563709529628474133682715616852801186082127012783946123167016369885752882825130937336473789208145654902586135653972927995676085485728858350378704773376213953595807811087528447282597413691125748046283704930135589124888583756065283832756328999300162532915518341125842703943965479964375603855932671780153525485920809784700424154895414508086474814898060996920938002408132471855594574675543748945358962722423901090489766431287201901679446169879093867029522566927199039853644182243205317448124980070799781120527656029320643981865213365297110640970839639249003744697286424337246152269169608508876149071804386248999104238470939841718138541576397123697188479645843092898999360943975103441511413183060669242163140494520855829601785349737458066103534637683728823017108426554522624292057760222250311756983693758349840326560173957369172077488519931651695385215668051780054253278233076518686335647070018062280414377073390453522908612518820815494460951001701502541459392415236907965890801144535458102924696855222913884234617600310906041470978518801332724327551462778876064492904248579186790648665709347688951571311805456286628860230625572623074781505336869330261799791453783005171651533380933491130353533640429424904340506807657513565170847731602693854778169955212440569056882450196390594191172486411657511504948535138760768488272699170922685676925362131128951490516397758852697377480586467732275798225459196197280194912995423277686792714488320385510869391552016769537501142069649440858771514810838878230383705120687646845109440282107533808920955695908250882344311500800904297588448557326259168197829856031658794069662404109079321906801819976001629294819855790779952020261604765951931522770470324654464322939808519838926307238872473445908591637242950159505346609151923096972775301255393492755873693557469094524016467228869375687952263679713352663622505319623341456471692348823850908339269462608647418995003013329404470762849378269025978797005317883408954734212355423779645402956075332438319181117124721785525805060019881821974467418946590399695247508907384890455234992402216214468018597393213645561649318477239088439628215038896755949980508471257513512914670349776607364464875477305863757081372509353464028100199273378861901536629957426244066720866769103261401354190516309196829)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [128285755817447095922408494180034876930,2416724951802412891149093475843,51428123567027524839839538973634332848979802567349199753745924,51428246145719072950240237724336542066899274911446873274619398,51428246148714055358946552117710428342628864070663685086156295,51428246196610387731380199390429882512841102790302652219823624,51427902824808628165432793264795248014086111141445918044493321,51427902914614251363368162242953560271818186816008965449881098,6277865080258407908755371220425545013912315675235505706507,6277790239317188058546010116581710070312374379327861855756,51427902869707785519728871077151489654285921911537326930302477,51427510547859457323588225717763509918491137916668225145574926,51427927416582145507397250935991420309908380246283255985509903,51428123576011376341171120804410895549483883444890895486588432,51428246148714055359060890316147022399273467045888330067908113,51427510505950166497885053527956297534935104744230639042336274,421299188236560575368051520471415289876237625853385598527578871315,421299991901754106715436080078369973467514623073698001211414550040,421299188506336668185266388522574847968356210290561756260367373849,421299188604413393664459524428315682897776409210698554566667179546,51428123567027525731896570169151598599705455177769155132954140,3763492480381408751883483223582,3644650234838908650420291540512,33945143970446965806625,34535439789602838222370,29517817271173190391331,31583672463447323907620,30108185121534821668389,309522645737445879256585766,308303831273912288226481705,302259202175839138057459242,406215605132538870822868523,340925640961069163683059244,360275538129070279925765677,442483380261475680100226606,308303831273901288814712367,406215605402765844656952880,372364058473490014717515313,379621450313938522672109106,257528946796054668970464819,1257898213499540007081870235188,1257898213499503969488221247029,3763491271455336935668464653878,3723878398533908715125376587319,3763492480381408787059264886328,8600633083084024328786146398639673,35049271596843900279592537636476475,84415795567524424396280674722102875708,696981374102595161235098419262847787505213,493256788495342665231177278,493257378863210619048629823,4090296556919147956344774661697,4090301392622498481251604567619,115167761988,115168220741,4248752881947676631531862562375,4248757717651027156438692468297,113023030858,4169524719433412293938318612044,475112864947218479671547470,475123491568991181428037200,106579531345,484794898125908214825686611,109799380564,109798987349,109799183958,6277802213400281116595207204356676800565713909643933423191,6277802213400281116595207204356676800565569794455857567320,6277802213400281116595207204356676800565317592876724819545,6277802213400281116595207204356676801451193653979010864730,6277802213400281116595207204356676800563876423402705491547,6277802213400281116595207204356676800565461708064800675420,6277802213400281116595207204356676800565497736861819639389,6277802213400281116595207204356680428966522260814917047902,6277802213400281116595207204356676800563876423402705360479,6277802213400281116595207204356676800564344815357212792416,51427755762111772186059104965081123824260740982463988925503074,51428246178643781390015914695016691147617185192889548012820068,51427755750139150773044348259156537674648950413384995495515749,51428197138786473681572447227911822337723309357208841118586470,51427755732175102907147937418089896350233885625945333527484007,30255578934535570724456,34682797512225863112297,4863988760683452012,766318296273044086372798425854835823856634039513683567,766318296273044086372311548987934196655039018584807026,766318296273044086372798425853624979575635744545609333,36602663928806581245558,305886274800611398999709303,421299389398127102664160598312241166556401153166289687167429285499,454574852247070182097589885,2505892906980683546669371758206,19797969280834683930549271726265984,295012731564574964215748225,51426750325299422458396382860430779602819671927501854485026437,285340734711818984811042439,6277790239317188058546010116581710071788528236390344070795,51427216218909988008742064655143917176058881899345475150321293,302264663006639271734515344,2476148492572930182314990343827,2416735833167861145145346496148,2416739461273719756116578145945,6277802208284534742319425024594579221776955631016953026202,3773396000105323926129932506779,85080734133505068915752721102109677214,37192960029468036306592,249913038346299138246847887147439756963,167502525477800362327216208234809530022,3451258266059571739238980553615310290099874754123534236680403444602536,295011698492852656843921066,696981374102832883205835612903788915725998,696982703330828670541330989334585740629679,2179007819572222628763344967346,2416739461273719753907621893813,286550102550674871739291319,2476109802223759500195002422968,2436525944407211570107343935161,264782796933714012697237179,308303831273901288814614204,34978161647371867461309,28272923436276186159383550415785515282282433690648752468153444903928764095,51428123567030448913577193563232991101656633924995359045883585,282914765478284221047969474,166173297343346817027320409715485775555,19797929666752836502499743209002694,2535573240645593299669373327049,3763492480381300689674970961610,277154422952952319775224271699651991245,2535534551182082530044854179534,2535534551182082527845830923983,2535534550886916608267968616154,2535534551182082512452667872994,625367261009063525255533205211560501327004936663739599424392992483,309522645611320888891643697,3535696995859217580199873484595,2535592580064181927611676497716,277153449070441320806481346283101099831,277153854956322717085961296525457659705,85080409565402373451361176314947868483,2535573237251068093545686406980,2535573237251068093547565324102,2535573237251068093545686013767,20771643794930082846628774470752074,2047375331797450698324241863148879224117080,253227345304788505297110627480798631775,51428197180697957205849968905403927105055082015692043064743869,4129908214716200112151453112254,2228539928253725423486414493631,28883389355890008650011861386041283,443691420259010822885676996,102285612997,309522645467100146088777689,3114405127674331008089093152895143266482818107235035715555,2535573241531253205572067825637,24015403004543045831202720606361574,84416120135610192093977317069605345257,421293362203360867434150939968101430781641682054761802957820565482,51428246178644877917657326445756560458884651312824797069875180,1611705573302584570527748897105199167051761,277153449228916991009379161167478527987,307102726981858095660537844,137386863580520859698400283787777232407982379243510,20771544701697615231096797038843895,20771574454571847336582542839945208,11419364577472763828998364189819329676368975868,16770857370669050256152377948602193532389824509,11419364577472763828976599392941548444656801790,696982703330828670538527084178204867205119]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 85960996273000836166920448120558319157798485235621273121291633390288287099842333562508683167568897464272097294972932966886576325929709997456769368401290349374375558813965751407160755683374731228769140849700287986392762909400440283190394413137258836697885281021630317047282490031594288468124738811574363970972619106541410776043247579891491204643590252191776371653337672021761288329917552889167913723868507418556242201078902272756047794582854820066845516781253016374792572559320107442449946584742990588652102218552944676666069816532181323647328932759090645214095138743134593358873069829790288697720037190936161430182470289201391518299687316142059378082202630927247305179013894788861656685649397441632042401182575286505187576080251456282277807197237630153069512553352136387564525412811205076817715258912377585392080830176453881766320264527491298674501229267919940130557308483310561124195447919093180840808120172379430007951234214574391668404158443050410516777056010840161137965702727140782599439456266077696019740819671081863908218568195285275197087672940594791881020440240327532650847511858162605987145352197234754557376649041732703214106339935947396788528029148067273466749734702634686366370773559682888264358196995236702686225065497689807310014625267053650158206747850772666714055129054139232520197581545685138142411448227030740634569822471457005112413918952230394414817406415671286553967680385979945395568466592180557175111741995369944540920786121556689164140575783468275489888563863840419293833547447285511483418310976274733654102427496729255904239036855353222629855667607425002581962211949036741713279648199280527173101891764123610720443066666817533708816268900961598399470769758083113237779255690475313944490604710587244081236769335621578826248492068270621890974074148753685687528750358910843077147040772883903949427419024551342217917442240513162416756790542194228408374300332285466896637060222653304120119377819904409012952688120114779248204850956088293275609340389119047610718911403413911199097092133174005401680249984894323758783892742552613487555896697857894754139077672741634150219109901113924994723254732669444391597849436088812196952916766970536033875088432359913070259110399749920780665112767051642600554071120584277905221898665214356892645033627121471501932039080867110841909837868923467713964089901264859527215986145725462726638181000378931080397645643521520601916103709536739934910466713473574398365103290933818111157049585755650436885242222212339657448657995897047388067991928389352538031694113382532383552614562684114446049578586417376412104168311252545084545916925929070905800484268811590857223550801017574736908917498494290245016570045761597363540587402572180581015075531103949438227779927287003635866238112522719416006614913735610688500625271468700970487392721518005123687164593692964086766980901331052034793570803605066453053900173228653303116149588611981413665194306327342127598561889752307123943545242587131438511136575096489614594799892053689474921802896749525299264014869780710178061816901609658602677972656438341422466283999423085029378833424835700222641655094461763560492779510171500287548871258422610776320575008692548160337184279820488711806107114427471169975073412462515092422513695971123582468922956617428535263350956096808553263147618088215615165299234738379631534178522019839695657613763712531235001852886177474159776657878812595298340977400491425965372153672306137439610636229624337135923724673375777776646556297218842352374539682080442837349968811589274276008413430233927748076721558)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [85080896402689043596913945956034844673,25714123104292052590650074111190522829896770398245949081524236,3114405127674331008089093152964470326534438631887736084593,291384330143556117121472628,2535534551182082505855598106744,84416120135595684984069883924128602233,24015571418791378763220315990956155,2535534551182082510253644617852,3451278012315126816318055096461239150512447851331022975190570812872832,20771574454571847336582542303074433,460609592719251970575702148,309518217960342649125509311,2476148492572930182322506864832,29856974723800044570495395517995206,10385831797359241744817104956594376,4159633292952730481638818846942,2535534550296548722721964988639,279289906678997778231400742,3451287890364642635198263211886760057447685131735099179091876954544447,309522349868830605951539521,3921925832277013384419533461827,80427868072397680304756257846635305287,277153449228916991009307096971806906699,34535493832798366832972,1393960089181281404404442694273572690827600,36306615475246240864594,82955770195,339717010757789053105084756,6277811198713105652323098361797840554694988798608410974550,84415795537818699746357208496049625434,37783490024808610928988,299847992103104139846981981,2535573237251068082550569998686,10304672454427731070294098092792159,80426732138609165279380033112810232166,658865095573719212305854200108931993082218,309522350535433726526888299,309522645737421678457887084,95841589613,3060328028448395935792596392302,37783526057994817870191,2047343430893508856518516177117276456229232,2535591377779136125314677610865,19148892559436573398894741836929394,317309547632615659758158690172641915485339541842368887,24015472387221949565572312933341560,3050424501049698372588841572730,2535588958451757370159563676027,2535588957861461559800857893244,317311739751245410837715791247498266083292263993186689,2535588952401153170626883099010,3763492480381246525530747345286,22068053988433535958433386604009870,22392978635996709780170508754622864,28272802101705035855884963137269001615053011041149340063295298991803373977,4040787420632753455921579235739,380168002392596665094567311982422365111180523290696100,3733781917667456045622029195685,309518217924197287228905895,696982703330828670540887690939094567000489,421295371660634727674640860671618339133605660372120024136042191277,1897351107351103057574138483993037137104882994967585767948994316800412923777554865,295011108088942715088804274,2535609513438380746313332136371,51427510547859456386929704125184997885903417194337553901459892,309520135791156390482876853,2139420334093258523610740038070,696982703249649489134464017534816590240183,37045314008291889781177,295012731672674566862412218,168831103683688300308589368647571773886,168831104168998273441974265222735894976,231610794790196187729035887090907535662363685815376490455711305097844731713989,2069121502376488532262019579972065099389382,32911838036754411624903,10385831803405641748329126239181257,2337507670653596776754471115210,3138931044100527113658425496867835318437169976910536710625,924931777783635155664132792036547576456193129270417896,696982703330828668119199543293463973829099,210649694735849424958978089378917738646354440598087527414064355827,85080409585200949090504828480282991100,265995560126495510560414205,309522645467177112707242494,3451284599154611700389652762315871391391702996270182948597131436661247]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 88623941652256703221723668620802717962495915721278932206210471095461723434223197882531508397606356111272255008479702264744758224154105061132239015239129655662246684655601940313910102535522050937234088251130365289575980794402404080157097816489009513829499018108542104533098274665798608241242094886678786355056252898737049544365835864000693737853727293521534830050266140660009749226422256876255460876535749853026708555693474008565856784885867079143980761317463768760155037392666552587855892691218201726368583566259066331297959721072258679907225151625252504836324194204393750907136113739190628872565231244429431315064197775530185667241055899112630572062538116944771011671025702275449017833357185092073757844702055111747992284588877501220185654331187662654358304200683057955592122916985098726862131087293037296361822152756242744219543079111369160339308602753468585177824296423419460018746582441650595949429074450726823072935204871751893761729110324510640048984537680747436223871442019243398797909386908699597985683316178574149742473074794283049035144925813299999147815342852506483583090096574371795310568395544040595910036467629140803639791734500074709250581850338143885164253260853888192559946734957230851910414159308377107516233804011899453955872365690511853787735669695905187863008176891729958334029587488624817966870892711492038069393403383350758671917013887301524036335087127724582064915529191309092877452825581167126667207735158198514638123128196812024922597943318895193331579085171232736775872802827561484172693131939543269437015112790001989382276408765921078429303579998614008626213587575220750914537172704065143224452312344372287456199576952822235714629386771804157687561425523489439354170056671141523655109726812638310838462090830817899225392145512403082260488613354979439712902691272185015228449216888870188543992842528626311670809775109459590536800101748059539963547701028448119253837536183141439858297444325848216007714075837714170182480038606745036236769794053205224275036913619178790218940822397593152125500000236045808788349896759265628560995131824446658745260224853860452787934225758954289988736292937465817842463723951045808021609571424581924392709120359885225099140771385500463448169384706150944246824957502448336680540285110382367071041742672177846343194005986793620879367657988609486398519922100445032316348412277128591200097577922113635920471933193942690007348120579713262938666092316088408787478253063727706051759337085589881520936656285067422501742074344327531488466715278742982340087218226879745583513106717153293210843613222197171584807709133987786641773902454385632902550933414748655873729203197684326470123378116689033057632151721386966628431652675661387000557251170805983749047213389595691406510966979549133177555382926215947840179364151325812414674175320917191214939516177404804273012717480327976701590472998826721754401489749367188329803772077381237940649856204710249364112365697826294501496083552742883339410056877247064572929445778145648512350228720072710779791420092107060403120221925406876245791568051228033355997227406976412863673036162339242888194471534823286197370477874436)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3451231934370430954250553381761268393534797962575785788665253927885314,24096770406033785638477357816879623,20771574470294229302108401752349196,277154422952952319775224271699652516368,35126023839124121131541,130939343376999906956111645967834192406,2179001774795568621825156586007,24989077512599129068293971209984541,20447154954256206821151155791469088,295010370201167567220513313,34978918342278345529891,309522645683378491520424484,28042438110221288938022,227305653569578170133060138,227305653569584767202826795,309518217924302857793477164,168822178809387606603971444087015479854,31879811277092125317680,2476152119645536931389383809586,696982703574168047623575859793126546119220,6277772278558057685276131398209030397421819326474917026358,37192905966481298561592,5709649626610922574880128367942062649970825785,85080734113695610434880810926968805954,249914336539356015725151526160764148292,6277865076971099660530369124378047854925754286117339044421,264782796933714014039349831,85080896402689043596751803175309974088,2357271185524969736273956117065,421300192867110314927253676908126209956259503100002548970708834895,3451291179163898677754566983460388865791096550552120470973536575724223,28272761640384837587363806858793544599548679632500001932794977197497817803,28272802101705034556062327345466870273878289421390589098798625865399999202,736385646435851453441022134830014390995975022057888489,85080734133484510092530887390011890428,85080734113695610434880810926969330431,1897352915718575031763836812410087094812614395597794866152950112963234259057023848,259947093583189105867266922,421297379940832281931225442425202671820538405403334769661990706027,3451291179766500450341287421979997534947283889759454103635574822050677,2436561009897618968197820128119,276876482852898333780482936,1306825197529788704183248399790405271722873,421300193087825593234388401486087858682481246841176188560361167744,315252277859302544523384398006034903054416327830721500931994931592372350453394852026898720327737103692311097041001371,77049928604,315252277859302544523517942012063530426709351393811932537747415376175352086857939036295883935590811849683159313325012,2931643911904662260353253776341,4090336446747819826761028803543,51427755732175102907147937418089896353861402665937621094800345,2535573237251068093547833891802,1306785320689915156703519384598061800758235,51427902776912295926950601881018249410140779833414259382688733,8544930113401492668063752561128819770666036153236563057782997230895244923397682193130841025813503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 38033316989694508235602009083918285545670690998425204390001359187553107853007261378479407467928294811653438194344004462189474534281742648657151911237937990281356866299030276043716867849878376818277320548953637872194093105966509052649431575633108151751280608161921683910904153500918805275992657766787969912789767635422772054485253994784574559510428891812629798787066106344357297378029068566482738728590500625210451973761865714263557989305141699106427102107492901251810107284068315724142115678166761398862142784631509614224224454102281134696619122061117559727984188274513587099427079853576195464885240258917621815591747813806210097167790975860451567763986288505550443556403752459744627092726509339900164908257372724225455475532725077489489784878197811135765969041372639794865568675567940893498649434272897040741580308972476198016297599230999035492309990295180069043710300649702932857724495944903959821047197639457952500486126368336187510876832739758740802396475670441753195655397968601166226913435006395381051438903877009349369660607394003783001021477377233516006000226815194685864875274667274846139598202380901529084828216625725432623939076813727007168341744785140188599128308071922296576573831706831393602308583680407463993434325925596878393174363584031070565085643823962986212990647329162448271471589690520531210802884280348022618849979062439470836139017978103723271739775464919428215620459780490176444498401572491230028224079315406596337101597145893725383303396810809911010639104031553927256235694917268371789926189389572408802505887114361799342696233421176423606480949758914991792666884132430092910494011395558967545260843617763699878569216612238188937123213241212778053296262008459829019299622869310947151712875227435981250389725272916062568531910451198545023274417792324645043462883846367893877269020954677760616749394827073450830820428347760467552544212820398238312742173663184659019686413681975604177512521480048788450443368026538862108150752915543334555311102679176295104472082313476651654902547650417178973471510804190342548286322801622752110102743793986819296391179235473763921656899981353395142403627298326532573168705981156219996702462480632313578873543422079732106509085059931923689687835977619298077509263695238296095010176105694296883521327241595527231111744273881903596300567163560515206176630578623196934519745909172248954211213509329835444002816642296685442511566398927826676417531319367434447704713555352679740065654636681649142647930582697958062637361405026112687549261634790898119434284500480181533031356951901669632592362225014296814247585599351204893018482228818863259914861213812357358249156815116461515969248558953578775169348171227846141607928302292443495304687496936692105331505577332612306437737166034847116011660479300074099788405451225419814378799089404119115674339877955385005650607028324166534153203462351693175400479835785333266259411403121166247695725322223347063873883127408828543999079248697453291804525782283252563058185120378584596000886867538283367039116088459936)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [24015403004543931401038843736169473,309518217906306064357268486,3451291176753270920036671595365083596571509616259121597109095441407060,30992789678531565876414268742540373,29856974740725743986936139279146070,3451287888354866563356695321766815565211053669102211481042292659494223,2228539928991865430999741111632,94766931281,421300393660803059049067917865657245622671519762639129471782002007,304684728399065841694842201,2693894148418124077380078542172,9367738265731277411833979673708073549715410738048250158430,1238086335986491268133580741983,301058541308287839143501153,309522350427382521721101666,51428246148714055492865361507330761248487776681778499103792483,227305653569584767202925924,305895130084535885419650406,2535602259293131190786664996200,309522645232919560387009898,2535573237251032038360120008044,102820191597,3793161928547610526922281000302,85080734143402544010713867017989528947,461828407020607583086943604,3763492480676610735434146159989,3050356800613450082206221507958,3050424501049698372593137065336,51427510547859457189783754526579771069276828280778056109694329,3050424501049698372587767831930,1065681701128784267321395332142932783121537472054205829,24989077562165678022353925388410246,3423140386208718216,24989127097901136785827552086334857,37193104124837518548363,3763488853161210035830299434381,85080571794990405781694210867874373010,51427657673417324843358152153732346467973244349379306698612115,51428123599958080668837965119178271533540180721953350203252117,15659902110184457077041474588220833,455773889440793453876878754,309521759789204022328335780,231612230407369371108575673031145123525724375063113233712610169257055114010024,23204334450932379557535878146891178,24340010752750362402902629859859884,74445774203715787254945616538280205741,6277856102254028190980332940174749923531726971748847230383,2416716488878863553430177357233,51428123614922394996810558506087288501925113404493765119614390,35273309543754053524919,766339488760441901249441553233119220174793458865970617,421296576079449385414702023892286356545291662733881421271244512700,2227012519653604516969650643044061765901757,302267613945190947774340542,36602664199287515422144,295010812923025336249753025,28485195987994196286914,85080896432393560500852723380489985475,696981374102832885625458337764288428252626,309522645683402684265078227,37634781048553328582100,1018246480063765580254678393094900955782615,3050435381382074904257051631064,36749337333015270104537,3060260319746997381907152772570,308309291618259886177230302,1852179557433856789894469164521,233350725533639666810723827,28272154980699952750918036685584133912748732885736589552843453087519579647]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 3406707203104037044080446841829037853153772164899424471362956639717630394287517413625159342517548510201247705897137291689310922925053802323513603824349624302052763140682613230024739941583119666231420921733649220278742778756288056080057275957870586608792789696897873892521229808036582300878685522216697186035653783091637662414006481502512490855092337470423736577946210915570642646992945497064842782240107393558487185370646038378594459463563142268072693654590840469530153256765423432175757951072411826531139673895760565719864761613987702315339200551168487849111189317658138879366321102579378855022834498480130453119686004326770481443076666248743919393802754479424220559775252347451400546948319651014241940869332759116489689775300201989724469750794482438699894801472071027532564326018285056459990028994269263878896168561429696548360699177678283751243142230347807775915584344345895467904127792383907420520338922044627958361903849244261976959216685522724417765232818773509803376340932619428357870167478089297390964068176371032287676805833281086799926249278278309652261451019847793491319308210519451440486740701721519893076480333871678620624524183281522934197168127003750963926940323630309973081762428435294494550478407000760914307980226714785921881374274242979105976874417366142613576813857704825305291403348002656546950682861189473013333481493217410383778370261715705674383293199302160195063131828229310547135475431036992706097727917416872258177419492216200147631312310916145595015228322962957746051065447566137057173244917359292543698488602264524005252034616778087545738353559457406563914892845010230988793594090393453729175735154591203180570441716777341690851242048078181050739073952563752993827545906888958589777564778865496676336832802818096213297863075602434644332477501929033941697864386362301236559429198721093892221606744150505201629993142434514708837418743369912807849260071150896067673123361227791196474945538414751949104516538255506904675351399649549181010759795345399647005014592366653424016556546506067412429184728242381977336355633815183662444629813748732028313664521742017292530318277070900119195993374023814055849310066346505110946496860045078737066154423493681503076093876154407462802088943173018178570209182780272373060192366525646620666320982224761181940716515416951464944385863538244538308634324468090801038897411291704988810142121771240168937716814945727050431958442956581613280639533490494748598559627549084248435094679085773999320515698618054171507869611844788407374280381176605833845966366970740019465472624765540734344599123305174859331462835326209064254481666058180889296152674230540663640837726577410040274790722324872680509342301248607434966781448023161733516357049978482831576293373532785780236715647837992675294614274103615864534368464925463699101090853576118382376653391203077542478380349953139733291581298706320614262041208490581423709967358401099379645004511273322050883761686682158454440333513416139877910878877026742357422620854772834596302029937564067898216862016586502766222893994708863294780001581102086673764552975199768264)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350535497504375316027,20771713137714582828477245588119101,51428221706615112457852241032164905813307059101142939914772032,766318296273044086372555036938382782699911675894865479,28558900518836120726619945607929416,305895129976429699126926921,51426750325299422458363711765116714156466203850261935248678475,309522350373323924439932494,44214974365898902536844484252674918008472383725136,2387032521352242679496432885330,44214974365894249751705042562472903095274088570453,28272909951363526378155838987116230580072351999341074188578297413385887319,3050387024349290319090063023704,479958309151519384916860509,3451258265255857517822946784418563937387822783100478713654498271993439,297423794045288006176939616,2466271568626570575564973416033,302264220284781517201022562,421300193161385380657452704018191434189380920223026287137636261476,362686601186334227162308199,309522350373304133230173800,302267762492004611255803497,35049241881443712377145271124762218,275657520292902210743574123,4413800345921789552,3451292827280098167709070291016959154411628179697566473596466562899570,36158356792969037356660,36159653829664943251062,296215310965552135168499321,166172485720110228386743467371007909500,74445774203715786664649797383481400958,309521760131528181208063618,24014927624686742370886763183382148,357850307612056555664678538,3723878398533872664338930376332,309522350427347328759078541,67797524626382444011397843746247810703,264782501767774641478082193,51428221679674157765768192544551197970446395019650898557443731,421300193161376398268389668288856154342399045947587481776227131028,4129938438451896205253473869462,8239079197257603154806738514160247323532513443498181533335,4728307938215592944715457995365783331179536024,3723878398533602450560311926425,2069166696128345225447508863867476994956954,33832128924828120125821589575048860,51428270719526714478825851396348476976492229609548604962545312,10385851600772502340019491095223973,6277802215958667207261037352399941100641287589504002334377,4090301392622498481252409876138,24339961177119318538453712347700908,297423793973217213431914157,10883814573794600609773286360042929405946896059,17850382539125298149991684312833725,3050424500459348492647939055295,766339488269798283627475504030035315880423293183106752,421299790740184599784647964356826722019263001093697049857635950281,231612230569076394965645233205798255028551152665262138665884969583811948224209,924931777783629687219590047155542843048823326352023269,362693684952237913229598439,22717170333583424771511195684871913,247857539806734889492553451,308303831273912283930992364,27585225980556892053241351174397677,3882326258719940343936451813103,3050406367162404153155515981553,83084944741267384262372136243547479799,308303831273912283393793789,6277820180004793591099884445785767368481178798059385298686,3451278015730385078870140370644317001338570608226601224553753075818239,309522350157142350796529408,33945143977044304174855,6277865080988846489764788958522751053953323749350732767042,3060255481682175350000681492291,766340951867732886446564633030179477267465642634944354,11419370021990472294843103106541252935385653163,307103759657210868664344494,51427731248169064108950320829373894403625885325850599142760367,307104349556640688754139057,307104350637504599325024179,307104349412525500678021045,2535592580064181927614629715894,766339488760441901249441553233119219868548684204777399,3927605124642086840,6277799224630012594273901274022873824441955513067000602554,35421856179289668886459,37340443892473248227260,37635411574486292733885,309522645467177113512550334,6277823171700250888335706505905184410261005758393564307393,37045295993893917237188,37634745028553745964997,421298585929104971707521190000292077771412641201722641677376856006,276876482798848542256013255,302264220284781502705278920,151133585935835589569191881,459410555597586292834475978,1911609144309626105837728669643,2535607091896852204378498441164,272041074776381591135363021,20771713103856247263142335768076238,309522645611327484350406607,297424236767143568129859536,51428123573012374044709586423759700443471076771740300044705745,51428123599950772223992789012090019280097605390038448676839382,454574999820965605759786967,411053227052551430178742234,3525789856442185959491767672795,1267801730861713414372449492956,2931588307957733810748174933981,3525804362961725590651708678110,3050430545678850488933465333727,1257893376615922043660958736356,421300192769030595561421223539738488761181482227990039344123781093,2535609513437822187798076268518,3783298311641415384663353434087,3451282951440342919855129045772173695120794526278016449166976415473640,3050387024349236258299932614633,421297581421163861094184439085083314718002677575531741594279780330,10385792154261403704605976006795243,33832257685097987925525783196245996,10304702164989707639656968252465133,33831970449157917228006705197621230,33832327020622881016240913838645231,9817716325513814066968274091679728,10385792185693475230774514389131249,33832128924828120053757393903427570,10385831803403870788840456084299763,51428270710547248419064783866986246230860507682815937967595508,20608176124192823071773857920720885,10385831800987052239343518724792310,9087618921352024811390322480586743,10304702164991035931339861804752888,126291913823769722112980712798483816447]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 20456525656956417367041328509048899642652745504883756085293636940913037223121335045800209593078752505698404643968742115679448242715092541734567435488146550324937783913173016676024261944751472003381806117366400176994947009916858616019299361498566873521045687102616956624538837498295381810251135056343707439499674603557052189084579908557281162726340303064782730393292164320926020046770932575660250988441755271424466431342130647366157555972072930370147500418800582574167265689431376216980363524047405813194239948428439943883423393006626543010095887339485787325904009366014733771292137245761641256848589852986688529065101062141944464666810363477797873744586020978325529537230333836938333205743400442416340714404589967867494347458157092103314130755186687309151062770980493829076887794428041348001280386218085144177335909320869307858836236458503414949575532630623637318716549276131485094157688948260699696942360731820663048667489500600870027482551138004159097948250472819948111619029967284283052157570460195080309841456249529338272672401061067359039648420695136115224465947869782098501899270394434549203366904767053168162372601994043656526487520445836625219884552925778665888971853479019305862129754282846211796067861153267097583476452370978458682066158008201389918411752819551943142910287514135704452105890527723357872997815411155620635365140448607921805063268014941023116960399810720027191414189588904369318775048086639793427512152956160150160613156915107398235161945262717408958376971305693117233609123588292380502516114542624082039379885870659220496904282455218070392359365508663862796153959397797093047618674562090592251935964232793932101652918554721499818822790540243219793949215076473369119330301082968812890620094378170471579269630569197109063028633690473987735658286521463590586431871198237116104771516978506269484898090135742908304162349922518216818667196100564871257971955362218490527807985204509276829536313543154459715294223592992284470743257762835403085724590733951743865897037355335097463558548982153044792018359184441518501246601269736012356750443524924143404250635372505990300712911854892754397117764275906050958631465128823525398371606531891867004791562933791849531895939467491407611530054823575326355836654009297176749355351977833677623033921849924331145223207952133945330310087329626207555503732490831289113996807505383471682669452573396811817816277928070300102122727890884184182681926637198575242429460327320497019171307162252359838394546262640751297722281159716607264130308602518724544414816473119132261324292230423294543162630333880835324222858044784486940144019044542657960211360885930802400235583110614302480131158679128861790703136801887284678025093770176473361512082680206271514928812681821328805579544546324871211710318998584888694266084111035351642735017173593803422523775684238022037864497137576780598498800636562272434329241113062896153839842003074078088894352441395434174968502210062817057559863995893097461866403677186507076413627457645974346215361524192632766306407319844481607198635869622460471355580678003653074780960713723227251910012213000819726697101723161262530625030857573189453811003960961367835214012707749597420899334046698901759288926883061811798856132377856008322727321778427213033466171744880788618665985085643638302951018171976199857168012790397237417322901554606926125109322658898103760473561223375990241918847133)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [10142205168611741242949953351458818,83086567492511346599498405828904493059,80427868112026271033429461185101340677,249923746557302365637018589203313106953,421296977813954463486010505033068387519113960480737780483942031370,1328590646215161207247715620122427906007051,1198451699891823006217954697230,37045548195469024043025,28042438110216990334994,696982703573979861394791368157268372234265,9317956058758073430759218042018397655946250032988809207840,76337109623497718657709129788471994581515032386769010393489442,51428221667698613349478774032790204451169172100705375376154661,29856974723800044516414816594993191,1677068371670753600593998911891938563760174,3783433726238307566280238637104,101210038321,421299992220591001254814766963466331296472295093466814058119602226,51428221706615112457863130732845011144588903209427408180781107,2535607095586705494857716998196,229723652998932800272769077,461847149182795861154799671,696982703574088819461061451322748981092408,84415795537755828520043395090938601530,84415795537755828520043403888373801019,1257898212318209692665838444607,24989077512599129068293976579416128,6277859095409381444669509421321287326479657471873356439618,265991427046897935565856836,1267796893830737750308275658821,137752239000742619627779823237392694635347325788248,51427755732171083554632378272214854411958255689340838193963098,309522350085058363916132446,309521760131528175302451296,31288920899224704032866,6277799219879061809955683027610027196563736048988245500004,15659882301934459951446084327219301,37783489987422799667304,307102578669209612637184106,2535609513438380704520614158443,6277859089198757711349922060142442630257785235376962838637,2179007819572727036320462545006,36602663981590121455728,309522350535486500937539698,24502408684908899866776931010027636,2535609513880958484486842884213,85080409585238430070431362307766984826,3733781917667456036819493724283,309522350283243135798517884,3451282951440391968691902813976708691669102948380735121584935834787965,295005647258153567937765502,631635859755516942799583328910709858902143,309522645737434879845343360,1197934844983480790348695737090046016692356,37488252056408373108873,20771693324627258228089778754035851,307102579966246305322246285,20771713137710154799146068446355602,696978715322273227605948756215245447372957,32322569069099636367518,28558900518836120726630953609339039,3733775873480106931761139294369,6277679483068777155563970862648751778253633096054027362466,307100807313368986607198371,163512407106055497606972960848680132773,24502408684908899884795727566807206,20771713137710893137283378075050152,33832128924828120053757395245605033,28272802098413625006761424435903095539406018064679913572006368256676110514,19554580372846190014905901355573428,291385954105731089848115383,2535592584787088904016773521592,421296175129585017056527994944113445444095538442507161358650613945,227305653569578170133160122,3451282953449089046937084490470251491480864418730219522927111280304316,225993748123297664182642430146966757565,304684285785520993186750654,3050356800613450073411470663872,3050424501049698372592063324354,299847992103141523242328259,3451292827280318876986815383386324117107154750767834806925370903011542,2941420493827276133572742160602,77050192091,279811905220486822755186775288039219428,696982703574088823093889658419789171925223,3842681952546502449131768652054,15543174385595347626165818096871581700310681566854304244063833456460022576283030692203,10304702164988673757277914946904466,231612341010571974094155182125328224458147238089385326241672037849608255480262,93544713900518076949794591823144157946632915493339,51428221658716223662022179138652909506294783190259650571641308,421299188334685196083892106659106762259886326175733183599795806685,2079960525695456534581293457887,309521760167611957567562209,3723878398533368230394339828194,4278471909355921905637561999844,6277859074216894046854632859323548666614219309413069857261,309522350535444721643168238,2535607095438789152135241966064,421299991999890700417663676942585379823099951610126625968845332977,51428221703620862405645469638747297936002746420419361205756405,309522350535468915193946614,6277859091756028764755825677028622887616272308578537546236,11419206686454350244372176581886262465469456895]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1307385167869769163957854694209334464891906647652265748260589701934930136578354890666439696394231654889620749728081055032521013246455406719191114411658689549727026114818314197794614390706322151150390621683435881523766545286850906914278458739549913662057794581693581548217786089667616126665433997143792252841109017171171927683687636067276605267445919840679556646603836990242295369736932844881725704169181366623290756494494937898540155666924530861451087656784173699578824175573965602983597144957377433761250557766984209282885460196576674596389218433956150651669455426929542010709447429175490241938372375701668967319266686121752278051320266824648463916132005470687157852034311911126157478679491734801045429162787968539118154421221837962962202735054118123912273253090211413895709608198216230418855897389228883032045508171304358097829582060627484771874516914013855585573626433626894518448381461373319947425117383354942617618230186325146579019350611536939004272071509821580327283613322209813154702552238269414926906125336493557106856583843735075510182813421821603286738796378085958815265393871718503793746542936525457746726182713246636311036329969229373146316080550850696399255870129695118685911933828216490849042690303449952413629595798676274573100006439490169968077286181150758998366497810919116932892719192231849954948817158700257489962084047139734524719871975803021868353210819674504145495112079617498053445484694613715981793059241412075055094089557788153135031521359896484774192571123493222876987276697645774601704376635137676456458501002940780175087483351620404727428811763752925967510718580515997121539450921255428416348109834412439801634694133757628329124373974332639332377826677468270402658605519928681591263396670393542562609882858280771984508536609660850901077001341066443840002400836869671798552714449633874210995285250006067078382225035457302712765216852662406962574736517090374408452220385787995431677597639151887136917069188542609539999824798779825498373970667811001344757615839326812137774260052934939735905363571608787707871776124370222310291384811030412812448727589807477893964735098121428889357210164012406537685575207882909205635532097349010991937471408953265078405649865836893362610230950321260869253183284636889943550730050045016085723129674202267135644842915743289281253249512188479178992764645976681054316368024877119307517387433915715426432558125610083346276058611512467925438471699190256340404138978864799431611605923705302841034062784180249675908980929245241134284762709605004978138571166153335491450273761056389610349756323086098029449428931533494818215108616215502465029006506756350239523399872559564173186351519836820055092659462414779800802204427177192117278356284870331093048539773083050155948299664381045051820655591027408125320622768654202867685346281780074078381596396921487094746843720211716074825182163196954825544587383251490201200464400042778328693628285231932392898149162021043773834748465300899722971299247275681684640334746472635275894881766835861927435708627000128757589205122069232875977806360501905184084032058577445940442728025746340794130413343168206538682970065215293116379056486146497554502825437168670667757996641553072710678059855606248318773589526010523727390634123457866340746609354488402077824310134790657364635951048)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2535573237251032062551523107549,2535534550886916590675782312670,20771713134087657849712969605030634,309522350427345129734841202,2535592584786602453677386998643,139590177919436654624849254991234444822585609560949,80808026998,11419032458559335565154426380376085422533878649,3451278014323774851713139086666958697406211831360209668515068743295866,2832589371556780382288448267131,24015492190628864643013307981308797,3451282953449383283092159892789359826383541795188675545642188481536896,6277859095045790094952666141621692604163459138629968110467,1897360154601980118378183597849658359521341830848952769193076523242131721054102407,6277865082452489025858005108828685447063742867790101783441,3090490883059096517477197772267039878162283625052095675131195981152297898278593442,85080896392761338715544414417597965221,2693850619857224027070871643047,12757365729253383274172808137201862734755865515,3486193907448908450652113347501,3050406367162404153156858848174,29856974723799454220641849069544368,3723878398533872686337485448114,372371142041228717694526387,3644650234838854561046080103349,3783299521305122741461758976951,2466271568626570575566047323064,3050356800613450073412544406457,28272411108421014433958314213326855292547782334489116954138722967161545660,3723878398533530359980925166525,84415795567535306647334745246839350208,297424236767143569740571585,2436499347153718307328715695042,421298585732882672328264048665400231616969217695337878794729202627,51428172615864298608054963670862786235789026268167218411119557,28272154980699952750894086324825875926001449582771213905373527034298508230,78947109103705966063154449762386762281616219003790049656579015,78143640081576470925383468716216180980355117506898653238928328,80554047147964956338696411854727924884138421997572842491880393,81960117936691572829795628685526967102329129493955188022879178,79549710870303087416482685547015223198545825003280998769927115,80554047147964956338696411854728449825122201874395244291990476,78143640081576470925383468716216705921338897383721055039038413,78947109103705966063154449762387287222599998880612451456689102,82160985192223946614238373947069087486660624991355635327181775,79750578125835461200925430808557343582877320500681446074229712,79549710870303087416482685547015252922406722791628390406595537,15542781571782375456490922947288889811231816103622469565920952686705160767037686096850,1897312203586715753966177117651834261795114803058910334025865655389632783200756692,671417286137377364621685790191838456193228552336836858171771626453,45169180346472129288354289861979755113953683808163218591221032030952432598,28272154980699952750894086325004303665661502026518819734256372715532461015,15542781571782375456490922947656706698509712063865470090718820732005328153044838392792,3451190793542474701036875772127932978702448317577673845429433300984795,28272154980699952750894086325004369007852130365422935139039771585675469788,28272154980699952750894086324825870484807135803225133782086165661447496669,28272154980699952750894086325851835444997081762402934361409634050538415070,231605493601894012935324355182109075921725465825330577673703238391156634231776,56377825827973983314913,3723877189607782855722345997282,24015492194255641885658020816921571,28272154980699952750894086324825875925999908040408337127698713219443139557,30505942512520507732433790361707494,308312980876996044913452007,28272154980699952750894086325673391363143353932110324865521569742689870824,37488107906035925951466,3723877189608089100496201884651,5709649635920062369688077963029934654043497452,10304583293723303614053386203898863,231605493601894012935324355182109165239043794338306956568005315990619372594161,2466273990020326920764349260786,31732093114755835896819,411052931922660649335399412,2535609513881012426525422101493,29856974723800339790458168908751862,302264663042668083249226743,112906711155224912099422375519158583611733046338554,2179031998088632935745348805627,290176585582277488735953916,696973397598874853084086703286658026480639]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 220399846805428972101276735017433766929534102221017740119656902584532500842616586359238916846989561130542988900220726224479455730239762268129337162301123419178625127845596774831109515235356317039747506863473694198294243962510219334413319854351173576516459936289139024606191123351233918509061279608836219542976191832087595070589257696972421768589635007104856266703018962037393861842946336934769668871243955729271548444305220353860176038344086939202367287760220271503033863532083382603401450494406690695940428242539054578241071404620405105758468680373177291576701272157347519850204464357201203863447919590799854561743075876534647291022144310678839413957932692135500688229513963499368069112766929984431852743612935819848357963127482164258013296689378155988699917215820082958213745260406826917859966884227303970044798433382801100259363915580241686676807315336412313999637948462592234356312272704539377120798775908690835642689066384059106577902777202188490976792696630935025762874155234892888469490507271707271655969999734604038406691846558691959192357508813168579036936455906349280111527216681753787598484473326837639585281273244598223775526371166453024141156568006868983669889941178292203490023035184577914528447202937429938906990341295135416982687910346956878470951419888808221867762190925010546279933756981907651808330821456771383414315489649152470199902256480069800189269152368926194997425860825548923984978812057159645885337718136408454257945448087187719260063416182446614581567223324146400531126979350231685091258607866054220033348643414201201608517181762928638480821957698855753108625518180464259878786021509473721172978856559447455922453816373108400291901006003769316208798702672379910095646178917519475822640544741645324071439197433301247348800561299796796683668570379457701762453217041898847592147959296291779034122707328322601838119161752052611830089916632969425079081060536056726341599616922819246788940337758938284442812752862432962299624636057736649677488674506109682294922168563416518319424869726940214846645818932422681329982463172398965864118198467941511012317465727999997361991834521376647918432512116131121117347857804176620765819703137411104343293178938531197588524084794086913894187427802007717911155378548536432493732551311369223716241404564242775565894140323520157692570809257246437942009079160893939397984237594700722545726715096446821278926053615628980695167955276484630591733217095881245335686985494496431289414917872906838180061031689861611862266454806861040187188589533963375925919459971915213893704743002880560220862775961031057861771444233654255446371086618572026143450455309399129249655131861127771680836458198939960218108944104247630306365693699883086486692675651038474117747077556194574164039005329977510912864132889064655574001683924484931203192746562211500781277643266408744351552811460370421048662836193942967346835951742083325114999256993569332357501097656378251687855963763218860102363532923791657671855460889764442638632601240410772944752518658084713644661481748612802564987747824350414244936249157809646575663589647490649826269147145554087200097154802460535128368000050210136562744835182448)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [24096572315075318322326908957762560,28272154980699952750894086324022869407829835756737814456417444406923240453,32026574493789018432525,270820635972322272112583694,3773381491076774974134491948050,36601078556171745666075,304671740017590956570485788,270821816563978181413217309,421296175129585017056527994944113445434192018128224119159457621022,3451258260233734722905154669787239400151241944568764718923380688200735,233350430457776687796888608,30992789678531565876407684022772769,85080734143402544896157597950016791586,10385831793732464303987615941829667,30992789678531565876379096182629412,3783299521305122723869572932647,28272154980699952750894086325673407694702555988412615197320227004214289448,3763492480381156550302202995753,37783526016212301489195,2535592584787088897419703755820,2535602251470738844647759029293,233350430457805281004987444,309522645052762382226629686,372358007833314454061360183,2535609513881066546688106079288,301054999191141112865399865,2535592584786602458078922712122,2535609513290716706329354675259,454574852247034997724980284,4129914264658536945875050865725,1267801733813949064304158614590,1257883702847082958498436785215,766340952447813601789307264261313255845170677061821504,10385851615280202633383372511421505,10304662541229516724192953669788738,10385792185695245847936828789335107,10385851610444499300870662751724612,3451190793542474701036875772073471182373035649463908340783534328554565,85080896432375420562882314982115386438,84415795567515961472821514555293180999,34125685129326089839778469858869828891488729713670889790028409297969554506,1897360154491619515805905090924372476032777805720517048636653288441412561866630219,17039816640556232254009918674562183241630753868,377257187873424867856103243684941391377231887823742147842720705936247620838477,1257893376614931234149139489873,162181475368061670806605910659476071506,10304702135972683325216325318255700,3451292827882699811573302021902444907458724247112254862838891023737942,34015257187777440819179513765073358359329297260468182879557994615943668824,2816342263238412145496437073988053400210923492722072388003450725149245472715711579,309519988901836724865344605,10884026937243897532069148304969246812118623332,270821816563978181413217383,37488107697127642145897,307089591692849011938862186,9024387426292149115675112204876121785485342490657546609772,37488107906035926082669,29856974740725743986920746115441775,37488252056408374027378,37488252021224001938549,149555918778703749344625641970375337083,2179007819572727036320462283901,290164629966042624360227966,1350391974319635105628897405015224504067199,231605493601894012935324355176993597248956846481837974486727261108732380259457,29856974740725743986942751649834114,51427755690266908698289157773145144892590701209542291637970052,696982703330828668123036808334367241249926,30586943388243852785925835039843463,5040556491926010640608654426259981625010463882,309522350535431527503635595,309522350427358332196889741,2003751407859282139348421240986701661512847,6277847114749218780975215480565668052025774992128497460370,217632033277260507711710355,1285060426521840917223159052494453521687704,1897351107571985900617099290513224815082177635302850431668837462099301819896603804,295011107998866309462500509,6277811192866340877662736647796292637809395026864461096094,210375524880676382836040863,421299188604404414198399763360786239458164200367825788517123138725,3525793483662492838916586087591,307103759260823715799409833,166173459780896683451999504693614683307,309521760131525973862294701,34978215690567396074670,15416493386689754300513593473180849,15659882301934311945114917690320057,696981373615975810048128034555024592479419,1238062155109366094078000538812,275657519914494292149970109,421299188408250972741246010606530932668910399708601074132748379329,183777976257533822238205122,198284497220412425254905027,307103759260823715799803077,299849023751484437014684871,2535592584786602444881293976776,1499385805048817800713315600310090936959013718953370786545487241645727882384921550076487345356,51428221706615112457852241032164975137949554266372310637520079,309522350157131355680285904,28272707708975181047255255904362904655436921426499182226893376809705186513,304671740017731695132583122,252573441607618231214372233678394139863,10385831803403281015463050269533402,309522350535479910310225115,200059199197423565285722829818145580257,2139403409131369572242070611170,1531978380670169578093610731324640987486821304110369640159919489822367579109290561859546719462,187009079671651559825880216226152464292824865912161806077810367754891687450525925537686760,37488324114027913454826,3723878398533872699523302991091,34125685129326089839778469858869812555275688080236080736321777132281996537,51426750325299422458418164920084514575997256268288172846523648,309522350373271147880817926,20771693296815618697057932818687240,302259497341767516307957001,10304702164991035066639934303806730,2179001771548941660451812582667,10304702164989264179208858186851596,4129840513689565939419996103949,29856974723799011120373950611498254,3763492480381246631096749008143,1366734176108698603591385921946755317802260,276877220794718876200477974,297423793991242609478182167,766340949771435614530474985927851412332974989869622553,736385646435851453441022134830014390995975022058186010,51428270698572435244237648428569125552564123597118661215954203,85080734143383199721626390246577939741,153543197137668628560356537483162887454,29856974723799454148540266781779232,2179001770811017834515887465761,28272154980699952750894086325985727041101457494013497071056090768869631266,28272923434630078951258894061407331856284436796288345383616456376215446821,10973240797101630572086985925557503430237103404,766340951912334376843625869398850267153188503881557299,299844891680778949317240116,93547479481486129985794173509716197149475977078070,309522645521136743473456440,85080896313541645766305691673683797313,3451190793542474701036875772198711711265432065439086270587097966748996,51428050040171389024376454422980560730818661525528558985061701,421299992220546113790900882563785819110254295342652518126845207879,2535609513881066581883485037896,3723877190198438969443599295818,309522645737386494085801291,93547479220145949039364622304612708301840705693008,766340949771446504231073852679575717657362936198636884,279289906697023172663289174,295009337021345648611599703,3723878399419406447471489754456,227305653713693358209017179,227305653569562776970372444,37783526022810445784414,166173459780907564964967657078699664739,253901431413351854534927717,2495990595001978371718526412135,102283322729,6277859095045923899425186634525593737319648075995157931371,6277865082452890684278205994279652449500817803069372015981,1393964739451144531069569602507021226878318,2060165573882382726713707865455,259947536305046874896704881,20771415959560454656424284305401202,51428123564034004111176517071504913594886771111238992450069877,20771415959560454656406689971873142,2476166628673275193671528818039,305885979634683025581581688,20771693316163154681712055216022905,2535573241531253205581731505531,2179031998089119331102979892604,2786699488393659199468002901825829295845066094290158732588132071083610620876236161,20771574454571847336571547723539842,51428270743479264813042019322869876566456364976439310563976579,257529684737875211390461316,93547390294838889475506653613085087712754827306376,2535592580064181927608186348937,421300394028679829532174208559986154944039739488824318369478256011,2505855422015377411451396957580,309522645665328900048004495,305892915628477941418534288,658865096222845454934085231954108244075922,84415795567515961472821507958223414675,309521760077513567076328853,766340220626297826627431812160785596287732628946462107,188998372617290706394501745218739747653223766976766083601959908665994334457541782524798369,33832327020622881016240913838122402,2535592580064181927607917913507,19960000754931576289883107172820391,85080734143383199721572292067951682984,34156647478486546852604745595626921,37488324114002411824557,3451289536471703619350703576157564981422040016720425439272117999019439,236623192436021264718125644604373083570,42188542562854931659271376759099786868153683368951738606245804431524898228,4199238910695999567118928192949,196746352562501594857970170831886394807,51426750325299422458363711765116625010275968896446337552459194,6277865060527600554232985253600174738015053294778315941308,51427534977982488113624603190919629020817860896530521552823779,10200868068416248053107879849809905458723148577782129468905,62682601966555750726551609854699972898566941976332683825315215087089850345243629046477561110547099759278190470655]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 330076576879277746629381198654383720395347937962898763738091525053025347127099578605627924640656379547983742483645696253225077676681349218386940631884502524547475222692036474777106656267165189555004167625542491773011556076483421332607980143885686993528117678267438113448445366378216795874497041609898751379192444192213886924457654105950862672781549165863732059269361284509253161732476290021503905521767429865108964236109977364030165980077048824964753019986159551509536850441344436387227828990966693247220821388424608772601005982751966341514432951340739742107742704579733676636944125201123514636083548145956340438322943993615855715020722524190369240035346891502387616475022774892847326650627377896972397635773506923314125803022036713752547203817477112402391548305248108680222761197560897335837801954658269688954973149718135004037219219258306997146636927458978378900240244659247533806720131239219868051951016468807440768751364016063384466848458351602618015446015080174699109734269247333685198588578188333960686720175674784831750436315026839766381545030975610490004681079984236758948637810172187549238608882168823476404862777387948774245168585945407756833925131181126879690742548016943477316641259566004662253460449186379961901851170368978304193295865509658177854510814042974971156558724190986046189682755873558914341395352848913705154615654866293919968312648392358352266491035372834342433922226561997197237552368325147424795305722777351183696743768640906251987462270389654460026046331687149644272694585526301085587420716191332147737479906237676103584086987181691608628177936072747298582985242657099693387001151182589007774366195431889714718299778816788877826402109302130029834490471007010553251867174927836035751026096208713839055065442818341971177266758477683621019191275024596476081728581741131940012017668331769958327716605949721910957315423592300742171712955202624721908280990762090270074929019117332830441519944816688750754986819498340983184855996604224042631570000207198873672481043125080616762480909350963558080570227057930519282676242004307130084063431518978098835222005433654906627985249257578442863748407969081470062659089450767313083421019729742503756338375074749156332301361655752013559663229581886278432223816620228924278255189142822080760793715731207688568258777064712042031607535435664409985881293771149824706816098348411829851276817611643080546289282573178270780066013598845300475924039919363384944539307497591711296073694017084216259083655074876439036734802092766726311789642916986956774854151002155158335663432367593514423627694843173388904314539136454823746536564387291244557469581047806573928074993453189866516588124883174469824667589337026241316258724313508305950495255049044901079679558644296517713645995727545773408875657356826938752500895470761406703783037581463869628464145697778787712544182712822009241960631294711675399069931488518242770446145980411152820787783507349002276357406529293538663978605718525927586192109727030351960480487416111991483605785843203731213525546428977703399977964266889374721250613155264017051986814554182312194603502037847972608261471738869588429094292009747820650958365404452584602839832130529745203658454590115530224529108125245969017385399975986466347437217392723168319084171269920615550321367137032471663982935214249215184860119127672652884673375678396699781861698680478671700171769800999882579834059496687701342538029997842129001697520629645508607331678554394116774319233524889431798637778072711584181615856136612810001114883142932477434131709870963211760478883868452870336871442613592732942927156831392618520305557977370649158191786203962411668676614192852498295290648815982671618196500717535938637608090804486771552548264872142)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [6277679483068777155568623647471253011481660213508051347033,2535602251470738844640778954330,93547479525042272951674296833028146900742308144914,11419032458559335565154426380376085422533748503,2535609513289851920640214312729,20771713103856247263142331204675354,85080409535713575534448354480558090056,372367009952535209028396883,6277865082450348127095691876756151284939083861404402624381,93544713900518076949745060918076533073442185193414,1393924860663981392229140220417980675434440,6277679483068777155561976127892295874093649424628657203178,6277859074216894046854632291307103552699283737582561961974,8544987156377498235480781523086492113920452622301390629029899005198761082042730043595661755164671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 483078026111854677210967327794463151664348125923925619373845568298075372650665244563208191639544961748593436998084295070123538815308596787029585017858931919066058177537648993826793690030390829923580805534477282024548507322928020881999953437523316359711038659036400898101052663922173070743871051357684239258983629996382004515831404394956108930149722490566218251697940336299752554819372852062080283938373992935031698278412895031862108088044325908299417058009149568310063682794105055795431446998934431443572708889955473693031307765004811539952485678744678885640304458864467978698987708540439144036469790189143710344212182713396060306982487378262803983555838120557713484934306944416062717748169705422080088763911712743349714791695186018347853670818661616233453597080439516289193022583942048204341072159335260453416286534451711185611193686591077404091871409942428036220446813405543105336972128244683338597401284170231546654662615121575369084119623977719333760112083496870900095431652235540733621626999285999134393585858003278597261335924550499906546368091252375364972256919546715706258629383137648575581135051581476755799992146283781448689622679502085291746090469189116249585957993002168167516200180413276547470337530841918968315183685473742161777785107855833179723264704546878040871920463931191953595447108300251375683488168733929305011493602185411652697848133067382992121265362398307144672587673277300496996773244882215234810959094074017436354034157359912551830117379904853357162308243833589395725623255876433454253658838054827509761083192961920777257498739462735715740599919640396348029429634967131851170767626310465003852523287904817393352608512332930175439489847334010549239824932393726339403834768411452732816031131801420572677926055848551885079608272459234556799300830890884151250699809352456835417563901472389528756684330986573480215525686719573314390563820780395540008683566615969853849649562981671299962262883878653005408302981544733606556198855669018201562857897945970607519438106419537506403396666189955752978326677088850592676006387590496594737872382113480275740878275225646853798306011939656641335647979060745162635458384775848172188838524022500587273110535615896029287178993332699535617977589857230952928500677725592825303293382402760575270199864898549337089690561256303787049800306177994062025365019050966471354436094718295652293211185744623937060496929001664511529524459128964066296498270664373745465436072246448530266273877517022893078676325635963818130815716389652359070680004339094912539101529123313098918132952334539038475368375593509685796047603606712491657495310203480680886254629420463613087426503831345979393045637048984118617617039139368670601419651097181189698472351263490590747374343550220186924853112223120667297419188810606108897242270774396165496761800260716002940817145375556357622621475190727054278353411299732989813261103416458657637128522600001839053684744)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11419032458559335565154426380844477377041180717,290168320431994189867558958,33650104151658129172527,217631442927400348351375408,34535439787401395218481,30107680711777067640882,166172485690399667443894345171471870004,167502525477800362327216208232658151477,9539018564645565298508724208522483029828505555041339451449,9735177993876399072378592627997722605331704162680840529978,231605493601894012935324355182108674535536474982777140384016803636429783115835,5513815960262711094769810774167450575433799292988674144436161136601148,166172485720110228386743445378624301119,15659882301934459951417496484358210,231610242623533435133923253236477638559836137121929979498428740849994309085251,34978161645170424457284,2495990595001978371716375029830,15416493386689754300491601089570888,217631442927400352914778185,3451190793542474701036875771975447925760477997648658991261895069149258,304684285785520993182591052,2535573237251068093547833894990,36602159508052907960400,2535534550886916608267968620626,2535592584786602442682270525524,421300192940670099061404050337679192209383358226569620898488559705,421287938664852868778915499520687400132599831418001495433765070938,10004897209068795511449661704776236265064853909333932812379,9735177993876399072378592627997781848747955823829618829404,9539018564645565298508724208522542273244757216190117750877,10004897209068795511449661704776241101358500235803375216734,9710658065222544850644859075563381738103702324344123598943,9833257708491815959313526837735406472793201454118811773024,9637098279260982185443658418260166897290002846479310694498,9710658065222544850644859075563385366504726848297221007459,231605493601894012935324355174435523319718481491776511869172237245170573715557,421287938664852868778915499523346180682337402847668061507118311526,231605493601894012935324355179916422046861713401554985980761113640872582457448,421287938664852868778915499533316364335169698067197874359289686122,421287938664852868778915499523347154376687561655209302949100824683,421287938664852868778915499520687319111923111039669635499109263469,508512334962577966448343841118660999707709695602069280503307741295,421287938664852868778915499535975388362960245644981831348578986096,41966770041561307690984563141883215311332397054438106808634049267109079154,5122811154697286413855511782033267133905440837740055732684124242192503,9612578350607127963709924865825780086453186672792234666104,5621570168039573250056851561143120994824646231885586872631574049630330,421287938664852868778915499520687399944423273449644845676219377787,3451190793542474701036875772209600745465240860924596544992278373247101,421287938664852868778915499533316607694335694137502473286227994751,506866830405256760406188871936103081097145335110967659370038339713,3451190793542474701036875772127932978702448312741380271160557896509570,2786652440900378820685747507604248289657009630086448879209314410603441980070733960,3451190793542474701036875772133374173178625799444883681580987098376329,508512334962577966448343841118660756279165865185998140654329571467,421287938664852868778915499537970528619013090666259344705347954829,34156746505225290970786595963873426,34535439787402737395859,93544713900518076949873819985955443704444059166886,252573928623278292400632431446867749032,287758586387105632583100585,8263982274645145768354579481933489868767612593002803144874,3451190793542474701036875772198710380495675982165474259267640633731243,297424236713100378507421869,3451190793542474701036875772095255901213265689328929928321408921643182,3733773453414660228882807433391,309522350157142350796564656,3451291179163898677750182255535496994429971834474348913748456804493493,2179022326682076018710340085954,75109576449606548619027552336482543811,766325238628834307324023018102913232041156549595670760,10304583307029900516083010196449514,309513494891214673652787435,10304583307029900516083011270191341,1257893368645937798705734527215,2786652440900378820685747507604248289657009634739314861071615249974396940126038256,15659882301934311945114943460124913,28272802100058124958037856354106972009537547437935591549878217320839817486,6277844108440127778408749885594258644818365934864711330129,3050356800613450082207563688275,6277862089296600554284063892726743931698785439148827519327,85080409486185091712195228154347530593,33832178442429691468968392284318051,309522350427393520863947108,6277862067372247300543808772453638544436817206149878425958,4169501750285561473739338230120,307098446130153937917880681,3783299521305050683868794792298,24339961177118580614623372737948011,105021344610109529284384611768929823084,6277790239317188058546010116581710070312608566508485126509,6277790239317188058546010116581710070312356364929352378734,6277790239317188058546010116581710071198232426031638423919,6277790239317188058546010116581710070312680624102523054449,34683500108955326228850,34683752310534458976627,30256281531265033841013,34093528557769791252854,32322316867520503622007,34978215688367295080824,51428123584991573820773209741232131250180632620603219666839929,6277823170238749251004803587701499577544722738737631766906,37783489987423336540539,93547390322061478829181730690155056307296284223868,766340952447797268235695059215067013864013952187672957,301058836402119036642306430,280504588657459513487665535,19797543379890340674634510578067840,3644649025913052998198540937601,1238086333625758402057611094402,6277859092851262935722807348514684288715037566854264826243,51428221709599499291925562413102849720937158327218491280894340,51428270755451888054745105562516622206775880674514160758073733,6277775265867002943557690819223898379384173288854520113543,24421288964529243737228144368986504,28884667045412752040769228589115785,84415876746694950045612314105944189322,85080734054259980406329507454762232203,5068976840254725538157805025231626670292946244969604467330513208387980,2727366891210872928628879163279799714925437398391705769422069991329039627544996237,10973240797101630611707111811769702385456687502,343786037078263155116477255830868078296615012064927712970139856656773693974927,421294366539632542626812782014434094661079204638558764296370792848,3120133657903849463505631944429265079011180949489823560706471193318570803380136341,156867727846904408840717657774124083607,39881383658228796870613430416479365528,3050356800170584100454366063003,421295572356178919358195114570199621666064122626415734040907000256,421292961008297212537434693680598909973620183232851359137736731074,6277679483068777155561976533847533354533172510824909285827,421295572356178919358195114572193950487092003498916059619672762826,29856974740725743986933940524132812,3451251683438299296175385307750186092278527795366351434308046223092178,28272154980699952750894087058030005265612234541898668019629962991065934293,51427363338481911134072467056458523605742133476470819671812570,4248752881947676631532667873755,231610021322747035315553275398361353158058987852512620010324127046143397112290,421292157294075796503754705362217620745981545208819127391282833893,421293161851032816257364914692127305882252644026788675231243610599,6277679483068777155561976533827713013653204249361920600567,309521759789248006552529401,421299188138441949733042335577186825233632809299128673719364659711]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 16490628758889432513769439031536242939809224319389148392011764296963667382082042604876840655825011898889314989504151108178485130373750124432675605237716450708053506110865280825461299611119290438956266783371741588147853072208900881363579349715956533842389915328907693647821750798062192033850782292109219016561678500801744876190586287236493963796889014152924102244672136515030397560178180596843386803338467237292068358230434390024140374488749746194847339894224258947882438377611984772583946618963376443857537554856266529325698222995452210111969383059124981899287307370778552661525497241500146522879539290122358877264009610994743004787202521151482909884827338165856151356725594556613915661907284916527981173888157929250392233203423725544451579671809104515540325090296804751985045297006494705772988134525510348454166833522913529253515840406825882734658197290710691001499432572082112607355001990751387808507980522479657225814466707033869949809786788393775523254203226376294150668156909617404904718527152560871265634819046054895915987017940681445281061180985583018184592243148089850959423300492034362450295174116729502256289570473304762421780220007280331518756480708033329653330736848908136092807888832774719820972684985859746500569327895069112835170480088826181149954898454027509082996362544854021325179296350202068802850812098548126512364110991891765434926412300656212817621196068939656955560321784250124669524739034295300722335447362454818257065320839114339376208691673099223780887501063322625884279229460562006117597572827042471822850988091084681682271923132505318167302714299158557772313529083252042359605330912610312672157478034190134326258117298799241482802592777751354257643875619036857963498341478249685904942848307466528645315973695174052013572273149986214176446248037880199147192299135316894110285076577877319109968861144644297640480774544769218220116121105253117471189773480653499451650718537070250723250798443037383983727691554507870192770525387180536431264826504160474255410083910053891708517165168147683803082407524795221828890021868985533071219455615391343605719946416880416290921922343212055701669126446604020161706388319770469040175089475457040439768021126896206417446083710725442684703043482103458460144974185659591972533936133844420811149373707239125942300377278761290163445435406784168714509338253453072996188578529617318965750173704877541973278777848754914583770021858762320870148066201562836246547381723031400741224070467423559566978890507124659786804232789110075549009415933077024581503045134596660963327180814617507821968078703897512582187486958167450191283740698034799175689148318102934866946550215741061718735015058363444556064268011423061330907102826067335649463619629286910388792033665910868329713264645917785682304872878936578270109347659606485466715924628227441115156320060270010957546591951370839244480628476775572832877324595284932163457309384507879533609095883015624045447195315688421500813152914743617174856825158281917111233546753416525873490329671314449898652760969124992371830637350842456104973766643504705864091698694839223598320622915082065908991594492870954174967897251050429755741053732972687178734620391761003748900064326082784385484269265370488390362725078082427210572279755810584142468804497788129850836759725214138712648994128408401742676050357682378334466281301012762046955358049566580337968715526564132866032707045129480245379640104050875299543961008970162324346792197942648722181401548376403596646023299613220615064439452529290820411644774413732164702762114610794703866543358768)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [309521759915375184396986940,41524357213085574219908528143230800176516318769545007213684614365143411263,84415876746694950044855696171990297152,51428246235523233799109958255412971254186161476999085408168516,421297581372121011362899422096277888809097736777239662716528142922,28272154980699952750894086325941022092237997737726567431420489255137290828,20690266514104481376711972817021524,5136291128030861733752845289576776949242497105320824718144583236561519,421295371047564671945830122562289666386312591230580682357009066696,766318296273044086372311588602015748736954611105311507,309522350427382513131170580,2476144861367694263810945624853,421287938664852868778915499527999695711196030645887245045106617111,3783299521305122719464814521113,1257883702847082989287178283811,305895129976396709213678372,84415795418963151149918903067333929765,2015940294936802223946459031386413535165363865833286061190722957631638283758086954,51428148107903516286515771508070730097007067524254049785654062,51428148107903516286526661208750766095182607564433436018256687,6277739348002763899287573045495160105546223478379837172528,36602375933722696133426,299834856075436534088903475,766318296273044086373366333328573774015049470305413941,307104351286267039396539190,2416750341606096287780224248632,421300193136898374884492161718589703115117700420291674703255612220,1524632498217169290331974388503337180474173,309521760077478384851757887,766331816322898932927979750559290780067250390070242114,309520579377813059704040260,309520579377813059704204102,3723869935610197326985517902663,766338759927525437819862345403603588406385615144528713,93547122446337720795688276906250092300451934677835,6277859091757099336641625066473534908501756997836895202128,6277805197420535480449455874167319335656726377290504907601,28272154980699952750894087058030005264282681997835025667314870627089558369,298633162604781393517914980,766333278002964003490625879438070898506332571216161637,51428123567027525776498060566212844882776892065339449825078118,6277742343715968031204992483460156002400224165732535282535,309522350283216752083872616,766340221295581522764296945871253968795990341987904364,766340220849457728436269782732231323468644946040630127,6277847119135507894145259413962191349309103913912289766256,6277859090295240887387545658299585504293111604396866972529,6277802214497031874352623816316444654551151815631436032882,15542781571782375456490923350274084866815522341836303947003082449570441860732129389567]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1442319962104483899977148044317284783664914901773773145455806687871159031293011071214292270223078511156350372189418211483936772115791479597125092329125061688462975796130521725155345620534121647980356033716560376964453063221396177638095222129293682670494296705440706305406116725231413128656236738236995710838053634397551719854947959367008208839848636371792689837240493850675205298795527258646189417072367981162147938287135256366828215386512911917331118491420646813535996710374745406943067940976156571525540047009081838772621239248802546355439708196595734943089701414588052289705404606997976678970653710116196466270430654733438725801141108957968777605466357077948972454941845638997188659343935216173809869834336737420803447586710542574320165947578800246118614681090504173733827904184524266197828418692116390974719092855871907447271603173766958880456491476694708855524834211544957185478621053972355169208300789081332445037505025045237726682325461817407690593081888177577583494699737453836555990134897938652425392248759114392197041803110016231787790299108039275847853406926901704962598046756577523538232873875462026564473318105563623878396795289488755568394344554765369451264184345932231260656157156670750455261186014106549404667085103274160817029671625975383400498063162870425795905377615296192481309310334567872515122875566169203277831980289647977105657234174014721899135186685694726924025634363510317915145982754012671076700558199008143693181788917068036091575359505273834178394442343590776099437831956685039098557557488643792829400431913613024823688195234626331133286843108962105612517817016077949044651703112586493754157202841283998831185097022689567834070226742600500975531596183428508710394063186528417178685778963468403909202904360960962768428646179857135686095615029229962002425236540154643212973591316160706843526467550736934725479789846626509512275172208676898336259269944510246390926887739553686485719324141769965555792263958932114622683042095675900814398364765227351497011957598436244778669767347764327692691163998653273787408874041733227998478585055910876586600469695265494454625596624159640364754528578734512606553562727984339344784137980138555812726121971817031545213513144447852914260928227378914749423801306422828346828238528070927633550012024732367112994856412779253272009576433673124245827915316387891978882324666253557821067563877431685186546153807908775084465629429840594354095772390338975070683695733076246399822994042593457901587899902581535469701704958077300461366578307521338005473592496267499974099984033964226183111374512424222742539356369030690298933644341252311829475841499938123490254216289446249293082512386559115342071935126595718711967130015421941316922523615535212521072512532501437441854785852821744038984938710508858749085622401941245655850369786731392199915761659726399938118971326176401860687012771339839435579503750349602804040250741075975055266239326002446384853324466140232376486568432876876594064466686372979619789445242508704187841717324470707044165998024332007070813481336702504778)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28272734695255546280996490873593461738261247207266843200347445765898284037,766318296273044086372311558891455689908388476075387932,766340219020616949078934605872452705454316586789514441,766340220626472054522446491378535796717036964146359501,2535592584787124941598073859279,340167534289597024009490662549346715024232312871182109771212343543661295480016,51427755765104927940747989109747585703889331197166354626292945,2971186667128732985179490135250,6277859092852868790828250860301141869444562921152788606165,6277859095045790290958632639240976851723141777115032366296,6277859092852690210638767600636783369541475601624553794777,6277847115115664762194405538226513500940607143381992516827,1532004247974765927979451771040203151517599756664011640267300391993043815718636380673791012070,193449531919809848285768936,3451278010506880157810921660485325257704565766272918813041630935035113,276875449727126210991500522,696981374102783342633197795423546388786411,340167534289597024009490662549346715046021684090368576513072742207037925272815,2773112635984218767575747276017,766338759124774833922950202524133526503109317008600309,51428123576011376475084485676160493439927530050570556607343862,6277847115115664653300724972367472271603979627461587807479,277154422952948692408208216586257214714,307100218566832089459207440,19554471391804572695708851207875862,307104351141971531410648356,766338758321833668577411175372202917634187909869645116,766340219823470999480329379057035633917207565802188106,1372178029283503742182183670969576860200269,37488324131624394468686,6277862078334535447475144903766012400616979849658588507471,2535592584787124941607737535824,766324873253424974598293467181705790858178982504082835,291385805883174381720907157,51428246109792073166291228708544633084552058252816087457770908,28272977354520198886000503216165523700103250167272556014831770862286581150,18256278348225278804215703251496367,3451269787403957918971854855889699642082719760861010931916018682211774,6277823172431001843117427884541136668921620540198690794944,38483182629837116463889538721491907982727255579730225304907086113222376150031145303065994046345784448057692696063]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 28454886070254728937014346953836819568722379493798883056653787807353397181714907997186144041092806680138440385442249826207887982429093875706146975309213187621654668222499632847126038844199962054418956625339706602856652944087409161187230934907277886725709372245049702954522280008682685657700646785448500695589736226468154551017827488522016307609789052701584968057827857454658172104133221565355875414827007328110430909868958913384947957188315517703701143776606979598116052893938672533775799271162024323457670405388074632077321482942265600716571053284866702236704100609983700990483787818147954935873630179929793877137490217071684981691740555988923136306171690694553186047811608097154833174926362654177570959965319314692215218333449561681036052195265708894855868072134072661383692216480743991405444133849434384109208803244363362657569107478235071263712959457824650276132017005966482891557072749279579034608936783871616934249914897268740669911578233715091176585187238631203493026668734068624747416897402202506685635746526866062420077922003447492626395583543032064290097346359445692722288169963485745494936492520387453290527497937151737684245888107429075196408653859792762303463135110955463966271860479574930988908934226000527205490338461820664045815026302786535499378865703516080288458439458614445566777486052137135957956516026546343946566109499927882779203479839186178137291868931752239574343387387755004194459584270971401844857255332163595313219811519070983172988661511821565367378769563186926625598312813945541214243690573425947807553340303951092847902835940441256574590085493329453185684571884871104040583020847297998345867868953252499795211770745395785341318286057509174762188077933618009802021533256578381587018911648431001592481527463691913532958040849135607366821343501775806381153005296384942562439757353587496310164073087299362606363861668596597811173460493669046343497416960761754079002592748514783775159301203424091457357758640951377009841856711235292620134002524510876873383093251047361050537453138627301384324035694469758908717046390135877528434237036965907252462348680979173756852676072987564078748401290900323971095379028712576715007501119181382331068875479639047875313764530456915555302469316059407014581268197387753912923677814276494758648469978071394319579691401871590868661198727519268188423828796303471153128211765419734940330543464303816353768488415806521019696396240621698918495717845914787965491980163189096745360473469432249662578834032171719957435794497410135382350767820340643299351685010676571366944671146782067847218732236899207890099310286456432526089987449532737566460381192584957970164718740708980624633270163915961890476337204765034098819919922484271794837477011997029214522907939666045089227435764270171155888586914625100190637182389233191970183704926523279883506367063373917435651447145795993175130270084197339245003593537649372540424369643312947653784937744255293391230124872694059054094870497489152326567537772560432978082174339216)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [51427927416582145507435365884237724150737335297726940282400456,93545516754568478344518245505579320102746659794633,25680461931753281728203,3451190793542474701036875772095258559425729680124312875213695932837585,302259497341767511475597010,35420883234627208654548,766333278315266993073857098681632992216631073253404374,51427755753132306349349048887060954483653450493833696351923927,766338759124834723619528287693703080434017308213817062,51428123614922395888867589701604564174306591319985009471041388,15542781571782375456490922947828421041125375896841320330407937069770434628913313034118,301053966119418794485788551,85080734143383199721572292067683250135,766338759615276890092187317581274577141548102555316189,297423793991242603572080606,421292157171476153965279038638104984061107546381871259002309226463,421296577035843346936215538569698884987173489870471214813936922594,41525058275366711608588738766697485683040302614765639230280867416774586339,80427868112026271033429461186443522020,28042438110187193479141,302259940063625287484911591,2816342263238412145496437073988053400255525000402180911802980553220217184281243630,279557612579439327967465225083861638279076341349433191510582420134559770521584,25318198064956333703130730309583551180225561733163054146162245313306195377705341202431]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 68115565340005493405954126374434806392477065996809779757167341542360777456637550439708545974126118505584026613745897869510652132899692269095009084729165076668616746509572339166139191511081158191137493112767106148070165018071342827277196511375060585133149248238846778773899895325424311128486204795330160015321765045005692645111875831403443906132815552886740963063766276017858842324683364362722707454801811086959800315111811279713972636180217564107565168250715066143087159699568737168624785428433653891759158559449726784859266903548049239741785035768634169819004288907268717706170116778153579750738264610646503318237664262604750362774763686847462185921238941892917766986394554689508687976936420748890399140841187534693688306720506968104250404756883534171825044939483448363891381881328097361230481736839695594204406276524694205853268121902711159488180911849668270556570669094167435789113084485293591358746761460022540350130671354270856592345180604619385039115107019509093201244135355673860460532590443109614819178871240048296791706583450781256829408044523770838100219542650416217302780451241520734778397814788131781218589718598013944116901853032042877209861915221277590046689659014222516495408979130777732381964971094312619009213387318927035391277690927738298605870732903380501934676227992226940424346731665187393329225377200368171091524462847803230149193085876488476520582477835206859806219020388610907524781544337225875623774141256112045662310425628737728717172392839836609069345775792934000891659618293909771426392885747016373095007020887605507396447998285164631715733027035293817366017835728449712205951859775319965456251462974398005826128951826719652694022185994932100655541868157350096789732541027823745478657831295914428870411781738959117473906316275616929018666579044611271788151531846532372820625032151401667015115422659356557394017199080080612247763831449896509978275204694280354769958748214264427270963860480185727541379779837397108631546164397148850759412118319624416810401056726347555153603883062181169304952926629310190005793440575277466175269057432800605369170418582599114625558308958814992528582796291317710894846134289158893474385232491634769831966059242864210889918034348263185668133337698282224941668886806663781128319627914211523903574260325769116675633234966872001968617403798829035980362108907475145505429075309574016856934496592101975427593791811445600236829245035468912933223850454172393220819226734089504854529020060333273531309830195346187178778776434342044468938326815533037381712568659417916889412750892856498532120900018055585826279906632146843155147033290802203102736649739728417637873417350840274117980952932208556526724531711587909848010785434002577811302695904383587057563101866450325241575334126781370275483871427187660551566305944902528911488346841904777921472688416522031781033127250137108264094605369551206171109384492433453693724849011704488)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [22068024277871707647563658317738205,51428148131860816991696883820270197997764507688553866182570206,93546810197789993120660454577238827462939345465683,1350399949119633007070807802238405031276884,3050424504739119251528302047574,23204334446100956482164211436695896,2832481768008691151386056274266,421296175227739569691187346162214018287941329843987019949315240284,766318296273044086372311588602016782060867513501397341,46493614582774780146861552364070258499622255352016557495776478073780351339,340173277391804101497558947976785802715462170605649489364510695657521969508717,6277862067372247300543808772453638543994401593155510382959,11330019991356033460312543572926672032076804465,421296577035843345108446434874874719966825185359333514622209929586,51428246055913449886054881463940206942728960406781831439725018,421295371047564671945830122562289666386312589902343051455883424219,23131798810266173466388809505235176816571374308042679274342316147323128789269896016352,766318296406854004741039058035028753429119338447942113,1911606726310340813612664009186,3451291181574501900582050880568174502077576522541912700251817874076144,51428098936341526760724479062788166813515761028851561441571313,1897367392380714779767375701330693099061700454408831902816750671942149164848427519]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 27297961931313086920177302454748914007646427697028150268326525505934248754449542591923972306049840935351635297175283064867597530900678155908397918825769153843947222048077601794268549093163297100577501722279315675374241229807315205823016109438050537399321449218430674344632507763472716041817847939689716587064896355746010800369361871493534353844239795930919656744523658389631562149637630802187225406065905257570896262585841272335832574365878474120111656560936135985702332103211039636619019262536711150423638923041658257683026693668582576663379030545691039387311479188052976698884635855881626250927036044676924792315793623526184387979833950610746385127001367750151831764422410675324652163757678010870093872663653992149707567460142064379177120407738387018390473947472088372717250959777304133902269981419495904197318865192352283468881848881886363264636547590832933917235820606230240670387029980905759041684045748128034292431536859107817827909939589850592516183502471926216531211481609246394143584432975033027487895357754704629913789817185652906080572549111686840463641511810191442771746122283720443125717433973043743005636366400033819143566629647980313107030223974927570003566464885683416420354475077379820507446395535514673987018717641036393973369909415531921734482438948219157136446438791272085431982173590194238050810253334592038436364506166579007682204928299151298210076310788880392627488889680737767093644182375162040144424493473233284210386653063286511124595667386786492016362396836969986650274219565993423924535153260043819882645727288345138397041194772966664417096189013532544112960740187969128923872689742293701343717344833782719197306535872116747110719867988064360042205226225080541207039221157754332636197962024197536949825316671693843627612406893412420788605724117452104554500621389649175496292895059302735793242281570887441754921081394397753810499562533337371087757311728803673358980958613005568260239062713753541981913807110175111660129188827012085584258447046172412166315199833922296969999449322735628876169418440145631620116556955035995152170672144884335668469235658789290000139566167807837367919559746781983368075313887897817786332563366359093628651031754381050343470308034053246239320947515523423698424890744835188190629412955417793226645991614323558589492467518980480777979766371168688078401478940918049579323973197002547495629350882523026073758693961074338706898734334940750423640373399836220209264706658314105286355813844940000641459477004510581998157166117410002176885564118649414220619210358177263825328843208505182685324326710392809005689835461431996458834614673861545257578334074587910083248645362707610658918400729684533757008802801664110119159513099141903829717699442757717905139526231776506710051054264711981684844202093247987989267835915772893759406092963648838336996094930199083525498233555693)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5621570168039573250056851561143130965981914122095323746009003510772246,217631885703307914542232164,2436495720228595410272739078777,421300193038654023570863949723221269605265558000155951792034624246,51428246055913449886054881463940226765488576106908202625348351,686226827153268219001080512834854854245816150591180529544148595465,231612229773729993501851666191514208574213770870703021451570909808694118888215,28272977267301024597394002220643824288844454461848904391894894348491076414,51427927404608062548143672930087384194811912287984388156994380,51428246199598426892070481584042789905538000965631901938529145,51428246214559818261369903562257923991847032866329784529236925,3050356800613450082211859149758,20771653682734361564889142489166786,20771574454571847300551546797732803,15542781571782375456490922947436009371096036339239865275879153374665300232909733016532,138255939232536870584416707444562244565,421299791132620204825276048965286273256932936090327313700659442652,2535602258554342612147755267038,1897312203586715753966177117606934737682621623442285217234175288194735941836387295,3763492480381408793662777603041,2535534550886916592875342836712,2208751026087516304783260136425,6277859092853403943378801146436353741715181854929435538413,766333278136817475342646233426023934085692914874495982,766318296273044086372311539078366300173558420876309487,766338759659987274169814422905575351052951084860748784,304674986644530335118046193,77103986350752824675209187641657504756,167500902072844253170382189430460855286,151550166658241963561844463319507186682,1383059089333352130878363270479694716515326,6032471215602495106594837207347260661793807166288490443775]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 436451312423968160306334183828124602529128372012038053674612118056993074528604815063794093458801111141912758776129830835174963789668074090710230055193687473675457824029821932355001484852162799170829117364694702043621755667912088509117134730104010183574174773493811977990558036474881880698256932810335226846668655524614637098465639913445039702809830034159653960137220503824075367261047944510257570551915030128608306231040801485581421331559061795455902924914945399137430914881241186455945399914249044223037584928503377613703165383925079774139577015656242021465993858800623990428980553917807608189046428097156843386474214334546087968349722636580481611608761841534797911851094955682976114229315626233156073989932528054252469135934609621744743215859468945642000116833836657442779637628395502412576977883777426537086745653565928226657855407232634304009971401115663387637556646388673464277895458237239336963552873097007541198779480792552517444870118197798646642180384034858351637051461192192209214290973909310010846179924905364070443754980252167650963953188993969498111082895638058307961024763757740193432541778909058377490937011573402285269647091280757981443879827033501552772481807117770726140085409911559459132326957974517274249959637378219510318976782957234509766267750444884219790138494318728122120724778139354900939222617507787646973709388323327008473920181162962854717322547005133405608493851297982288732032547342081344101275885426482093493382605093657882700326337210477893648605849140587651849272156889380099927300780743096538025792765752481415637341554079121567088413344180290164412372646769579023538323569558937628739718748297141055500582347415963537780047957867259452335430419103901089546786914090331137021238394961725518976904017155723828871061545876412701432780165803075434321076848353703391807953252350611443356162144379840049335455465163202051216030739435540744274223679918296466170884257388571362144246865958770506970081163230730139947627178460869548432929973943829048235074594445554594304601964125906610333059001820134333928142135519192272056167127109275944841684118468432841411982671759815611086454331777340597996837851046617231762393245206757915816060879178906740522935921888499422419422682502039147266190759712668679568046694201064443889053564885224795846248959841770568622454784872502808900779034947970321851903065569231936102179331468583516079111117419139435392583551352862214106686597114288903188193582229985730842397658970105993168287401613265680135315608713889534046682493151151738253562576135098063347570225364383197715092589450208912375207381646728136790745669699901562997156645448476123215269625154031924695241234652451841740881610623515902404876937030291879279201892038655021723613498292648369286075142441766659650870971047239413922204761774351347309008600506297205721165575087552228323637266639134098151818354795216271200609780650355379789877724419843495126051358001288556517744328632606476413901954215972620373227097190969701472965704200753149)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2268180606174307294660212995131,766318296273044086372311539078355822278800566729323580,2109704938332592719011907384381,10304702155311216668300309454009408,51428172624848149172717134208380691946252584120805729009710147,85080896432379053391773967959612077128,51428246223539284321130971091620085399533795895389465225770058,2535534550886916610473971430541,46494315645055917535541762987536944008804614207722625751908264469641606287,43844045120303196323001060026456185172737055750237870080288327822250128533,3451282950235139287877990448907075387459003662985235280526367746471291,508512334962577966448343841118660999707710909841343839488510834079,766318296273044086372311548987931391128626355619444216,421289344858250219958462090510711112842473821048669628131760715259,93547211611203566671877002220167735133446453114364,3451190793542474701036875772215054570447282099639066083941820687758845,766325604004243640049752569030170911321355971890296318,421287938664852868778915499537970528619052990678542873286140540415]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 151632115937291568900793045252601289697742699050289698298882154341176312968988591553734488102270716876780585001854234087084578949990579977732855737203587384131866430306010595672502582203506025761721806192528322369813252622559121063045015374085581663309191454442189053497444030756006794351048218409206662835825716973045409746577014965344913260088994112030440404170422824942456744543906779201434340289782829968053636547818455236464089457147471013340283942656348269928680782677268841141146048413830455370124678282107976765751842842405548956296665122528670393419443923712542108934810616636395575073559786122997339228197444961485654269559908506035468894422754282779938177121321522234791382762598129205147335196808865759002456480304684701344439944150662046589813784318948574266165641891761479095956536452363082169659817144776647244002539647842492185213871345268983964034616752035674561413414458153011494154602966454848820139952615697069431001595533314931279463357753477568856062357124094505629466999555374050064842454725719503482749834216640625917777134184018997781696194514451891744004150370305729197968160203871886654224492960348439274373502945075116585305323811992570574061948252363772032197059605980946867232383729554556489478139107581301293355810495070665748628029160086850925073006164487918421546741851656289387228139382844288817320254038222743073623936929992732144312482252721599462702828075308248821395449806714006871829176415594575320510354227316080464885318059404300680790831945556433651557016482967433980018806366331246870531843808013527737981086312936239952415474210204169627534739718930591372091229475130700093096297196803579142981240837804608888047037055030318626944758589423161324258118173228462709721981543939808595927590430105828811263354858791738430131497698387539181704830644757139006972104014959842378721106845762307074830278931818293071250890346769317390702692261405479304361770921049487516421874426910933013068151575720784564417730295867977245454673731953890522300211318414405550295674988876958305735499384820649961276221385027451915713015738345036251957819228846592803303941595524439982042653744034583368067821746701541532567694994341199131786943154686949995488615994388637381341399909501041601476817345277133553584220930080655730167076389311448071155687695659896189937123366832560787145223920854889720835706228090270485199404185719432448569182102486329806997482948909479793525860440253061773062938081480066381147159144929985234165374021546096979199739728992868521458677754236346076736233440349215402499954955046569791454038497715804259594800092393085006141680267736161951535906813280407542441195601207141338724233602549592885670377069014207669607508258777528212182666160720140100988906248717971768322672131188894359865962697031040001782406763969152409274081151174076932334875073635433458246954474297749451472277616)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1911606726310340850996059354624,2179007819572186580172700562945,6277775271713767750888484369325832371861229494856557311490,214005550966275606895310340,766318296273044086373041884106811101520716738833200646,6277859090295508360213658106243165626505048683934188353031,766318296273044086373041814768868946636229347443521034,3451264850890114288910367924380770136684460891436025540363395053958668,36602447773617727256077,28272734695254943556603302949289438382718920730064140318799477768048653838,421299991607508976558478911895214381961581667720474496246283023891,6277679483799572597505866233891841380837051722334513444372,766340219555862057097961901358607014339182453069231637,6277859090294750134876908065056353412083778639642985018902,51427780294009393208558650525296615687514672345883414472472087,3451274722511411926398032246179889051091585843439015813799310047622680,766340221295320182583350506398393039605754650535704091,51427535064795685638716414133715387594653068201810739795899932,6277811196886094801188278530304385299489224514733551695389,766340221295320182583350506398393039605754650535704094,766329988509155632758507249416564814402865364236285473,6277799224264503380469984360733103401952546306442111792682,12489789425395050826434595253375788829859690027,12489789425395050915569909139080707196960159277,2060125676673878196547737531950,249915310332672464180934190516688696879,2942298726809091503199533399524535192360199615505786512113159443711616720466228787,29856974740725743968921741038106164,421298584923653189926381206486474348612469132390810321401297548910,421299790740184599784647964356826478561008607520897260995030070929,766340219912673980274451871623178506701556237164918419,93547434618655551978108417577350713818640645666516,421299188261125401352293755970101894829011051019573544518210074325,3451258266662271621474793435477025086079721658687031174598298116077277,766340221295516188549848125686269000871363442491307745,1393924860663981392231650382873638922041059,28272842538332621322883667875680672093514164937915804970093452590392325862,11419032458559335565154426381691154106986837735,10142403245062212829655950536357611,89890558366548670679558674615342541302249541908210,421295773493213538435343121000352734754715299399060817211158738676,231612119723235925916692010539309321292337342594091660621568683083882698913528,36602375751213969356538,692808845382553043169700389565084256226118506277097175798168991484,51428074545133534647887230469688220068727413576391544934807294,6277772272711649689868514338057509200682212369209234864038,766340220626472054522446491378535796717036964146362279,6277802215957418338306665345163922174357366465667519526825,51428197111838940403399409711526669746216870494704079125919660,22067727163798470253404377688848302,766338392143570285450286851266407087734059147228821423,766331084635383630935695832842240554839909074037847984,766329623133746300032777629157407248261079059399653297,6277862078334847772246122769084050545275772151364653987762,93544713900518076949804495343460062302291222640563,51427853737054988218507141727669470983925299946305757004478389,6277769279556296436179337856911010489117100652915831650230,766340221295494410478365185624607344896487809325774775,51427240792717265232408573603993227306541521541914299953625016,93544713900518076949745060918666360491846384170937,93547345415674757855615851434476308156510169413562,301051014280030657893316539,28272154980699952750894086325985737930139470534493979297190336563147421645,2535573237251068093545417586639,691534197289249232054966106961318315866064,1911606726310358863195545319377,6277862089296422148322475647741620110057213479501237106648,4090301393065256367818458085337,6277760300090236675111808413520921926769780989796422039514,17931710215304750568994714893432795,93547211611203566671877002220166672266341133531100,93546988603751581365645586862983945782726073726951,766318296273044086372798425853620403161792005463291890,766334009467346622275335677907139628887086777383204851,421299990822787449092777146207336470449470124158620788727997216767]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 4845719314227502315188092388996284759975311964651936302637776411877164626088980148478942329992436912089805920841116438510457733334755698742615142410858626674401705143760807920148342108333859240108704217323109544417852757420253334436387502561355022748297876889878512065269779888494436632943736096389973911238904652979079163309517777485856758619306977903092343097275651899051859104156448267118413038864249806536260391260990145319682831385829140371847708005611823237243998695146276426726960405782888396405825037338356332504311031461213689337604961968498861195289806690929469082170200574912929299186096262208319972147986793319853779023980698152447495010013823250727235990539429576802330792345825137642742159824849523836115437386130576792610797443942253175937828148342692779078448346963664767889810538494039234935970082791931221067085506992504147836438337789383103218500226698574890410796705889132071979149342917026499087346347819991516262037672433488966104187970095848943491927848480962061008631838500396543341104363937179335717930196670550783763175550848653466835626824335486327339532729948385063764612532395292035216606442019005953015591692171851328281717144445756173201582465902455411268257042964364739420558458402627065640713451436914034936099008876967856688861967731803075959066276624800330499559748179550927487375430277388549516597119595741015953700387137952781533757782360312461982653129634249480743695901221451130180773060820146554984203103238814663868438267269083610355749237521140514582782280530783165128901710993042416043725224413815435589170686033437856869132398042259719422283401200225735866843691860387614345545450848197730695282644742027308412969878989640873857586108812511995279644556287128921820008578221813756330955983127940866818628931238200089415491158787707469399746072322515940152729227192829397877525350826339550047671928475137197713974035177644134160646048739309229114369273799498417704102768679118396632743436699928736654783867292675976840658732852402304623602274572622935893842553178953187876481792847619810174256230970296281884877030358917906880800098333892470076172781594493737033772036052100813202063468939343610830312458434460085360292117570538136394046120317553990141145345916717166584685899323985685018393143372626357374879971536676643566363991400803228461952122398647583661261079439656448303335336375998958724023385914080066699817536580932566391905003938994476260463860483480948877903556127628160981272906780439837614408703785368478214216632486645211265628288839634928548599235916343573787396110059643369658540263864986782652713677234883202172489849109816674354863475764308020811123694239846254235358902490643549211749115538405067651958422887324959282063540035072426535228657230817096866835912060948494578020028088281203867281106351533560270834212939456334740963847801667903163317590311639559257140283742223990727455858274896960271595686321882546131931450023464798783286560576285037660954664653580172280775841571129850543822206412729252687344704576461795348860351367195869356904134534901069471688892763297807247676218693684249279163397044624164795739989774613987408120353375190959054872232755175007530982478334549217788174594128556254700570429966)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [11419032458559335565154426380376085422534506546,421295170817887153160174671567013072091150184210139176408119031863,372361697308262978403547192,51426750325299422458363708439450239511363037544433753392986171,3644650234838746474654217844796,10385831793732907764429124641896509,10385792173606578578142231270144062,10304662526728900088688150854547519,62074259638986568169963847792805268101694811109626769728387136,628634167647026007525656591445347505412100440014839366397134682179,6277769288691841340918236524207596082506795664867459381316,272039746358558318350088265,83767923236482936889780336039410992949928729266151678196627531,766318296273044086372311539048134152672089120368277580,766318296273044086372311539048139170943095100904093773,766318296273044086372311538958670985473256373455730766,766318296273044086372311538958671280693236736884979791,766318296273044086372311539011864902199995962925561936,766318296273044086372311539011864902199995962925824081,766318296273044086372311539048138875651074733475412050,421287938664852868778915499537305671232219896314745634537641654356,76737569292849854434284251885418396645866667049938609373493333,5149771101364437053650178797120287429355582818047816716443686844807254,460792702800262991225849734824494589194248656686989606022522910807,341072159986763556786237310869727044702840934293624942358778663514991447554138,628634167647026007525656591445347586591243158008920512261183027291,231605493601894012935324355179917135817737302203381128397639564951231941621853,626988663089704801483501622262790154936828259926858486101633710176,28272154980699952750894086325985727041767045206053479494869176799726450786,470665730144190227478779549919836582823826059167203002315851642979,3855693661341206343506162072943344489648287210372862353779182180710500,231605493601894012935324355176627775596023147392857082181906163096513495480421,447628666341693342888609981364032945527900903702499360134794590311,189994476558657676019442318049947384360649671878230977733996261384735878644654813907564665,421287938664852868778915499537970690878323769212276139940665145473,130089346144045516719658412369343649590618891499650,3451289530444680540512383141209324021523227495023318639348912657283204,284126052769405849864484999,421299790740184600515443406300716584293122788263251360806297974928,5783329848042477088824853651665248084841554316616605480418803461175442,346499914169762753446717200792009335017639080817532141602156114723735770282132,302259940063625287484389525,183036322253978836364306845961400699887524909511607861657237059712358757569246060897417401,51428221631767594257621143445079104152372734214144663238260941,696981374102783318449663096014815036487888,231611678119329265048309880786658644010842390645839830590378920415043398187380,766318296273044086372311539044515788009419949108148657,6277859074216894046854632291307098722014168185461202532857,2060165573882328683518179424762,377268231139411710729453121614228562323118262813844519189971031686728773024255]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6149909012501630009824642171038780909114805946639569696106102467926272718654894944043094326301448172996631734364748174520045576588934213777904451320907844542100031960250699871545744347389657257388442622771395607032265349396783101809680293550973103714317673532297121743768625167408383224502727130698789353672125860335320081877671804491240392079681427028799118322862129339524212797140544512962616027823249447314017485383650456089713158454137570918441845694325828930177640007252151483562729357326878797953355347263044702233974851860867449053932166322611892354560301657618909137601913144546084638796454529148384432630842804600948880769885127352623745641183211404052739420105463767737983215158887070573019332416218591707191594865311467919654444557131582552736367027758335820349504847825974719041853854551259782657314031751143686739052660482367318270805109476218800154710692289789733648731541335080390045301665558808019196963900833572721968191247307146271718009086051397252621632430830381159260106225234725215354466862892646556392672396336688467684251949519000075963741666968992782063562996527537235402639496594390751016520222533552323913565164184022761304930784961391340861760940773291603543157965740395360120363823582788470417632681092344468871956711273676660494159022694505196782736357216520231052410499263888562893930369225323873827897126464047560133470234233379082961285775225399947423289382394239328030742997700520833837815859259465563233501103851910180716017043705959309817703415038760197431534337672174519951355875894141952157279393725499314001280620475622941272825741522896636852607142424224647484737998779564354878746963127513303913936435122343951825880442336297494023868313878823893360469876531720172148390294153929612664127014838153223163571908445317055101302204018237973017060015897011366864494464137261233617125034133849664403033145457541625538520765035533069687183189489492847337684439104510951987304602666932407896134386358333195497127704480428278429895803653781942595326246170176745334555377112281361216077832149854680343479823387983196046134217917727575463539139732297044667838361757265710537421826728947274002448451267794587791725713349692382620063578458502983694081005824396074364118781988253019803976511236811947822338740881335226957287368286420629604310885679035133983256138457550965127614174306161421926908488161750518708612377834626685041932291898179233179515625953147330052458941136903880449574638369722236240147433895449102365016438678175643605354948196944170254434972465302648073922742204908055116815244206165061139807613524856387170813217173997075360738309443570698668617062341735771806634737971642015508936169451100749288997572815795421308018124762126268005411804338324342885208190586752618580522131436952898081170704672478101400668833898731716616066411343898295021956686885008257343619137887636930926840390788259611126978564325957960946882827764743814955631064242779631670930887919973352721653271878750195911010743074940817262134168061578361889695514856781063140438346371884851796460766930526109802404103412073793712739770084)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93544713900518076949745060918519867420760536824495,93547390017165154916862134505914132493120614742750,93544713900518076949814398863774003070918735477568,421294367201760417518677838629447992636097789311408725936800316229,766318296273044086372311539044513426519933739624348518,28272154980699952750894086325941120106187498850490075220289478284054150131,93546319581395625446951340791437045371768327683071]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 14665297735612996068331991280337550793326426830684015590905824729206208138510062655980854574829432042330684536472181513402461069905773077714911460244601740007441647681724155756124934879539782756504525851451073732824519480509572463085839180001920168256688472138530404185619274573149695380988264053040872221340708620547432523739266054552734116703517030590092658325963357370095972617679065371375247877063883769865551292304955318503706320785562711952746259174004039504670250760854623380309164107416989632969890945318946216930011600536826407736609363524796894028654626598998066158334292236030681167224496938649018140490623354345700801236047806147874514227039141140642622285163310685065359495977755553642724540242497716874471006167735310526072217037635836551409723142979122842509023530448313229761240067747314489197565112088915338379083861730079500009470065443897092004929628190303727440767393251992451593274478343529263494195046048739197590293399651803774435452382923958734678888044503625559723471683036081704807263573542144360366279566532756189875841194984304656721688509661497840428755546234056355785059580973397617777730423439023747931295165021772803549455064077977009945913603393657243385252134417650490623056245937300271667995739858194388370362066648882557058245177200510042039723342895795363481515463975184833834110110357852064132722842345002777688434957553411453330329070736252828356913697668454061260325735564238076022370116354786784497656092531707357095769750856116510683539192487019882455699010691237860877756695852251171802257994039967282397781447937291156754581100577712896818825677272773014075669401123603717681410113931840909555920292803246001998500887827007665254991857801153151649778007406099759033619192577666304383817049040869796734126350561651412538464425291402002833496383057398772446532031056662229670165249239273900275830721018577360350473557820123551607020232491967327900724480324209971034115901243789386573514366769318010248719726553570634150238102808974846517171013905465576472584355817173073495805002600508993966988729605538136614004958575621431098745270269073431363428810149833382792544947774524421406272874434965348918747206816994093827432387887862802821197970819716786704380928644774319522841932255731285577673163834619179010797274482189894004468109411143116209330845665766191866964375408153141326265762021187944007439728584439070601775233040285135577431632641967034412790651918317441648726712323346988534185266275895974539548859555808892627923567798425037500257361151050878046018574648330013254007717576126632780205108123747372271938334780332228379613848059974044502090981285206726530741100708976712140000543277806138105415033267662464908125917588034445418689121876415059711043417075106066334616)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1393924860663981392230764939010752615071149]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 430 s22 15360 (Replay.Compact.unpack 430 15360 1150462007809471467128758101139501569159974348947496828576122365183482871181653168729449374690495976105787669534026129569514535738558737555172435440557333377295316788358822926308411483085470792463762213205999766952808742713183109106569969358082874185119690076640410282238441688870066969152454066518027638496358261139930609140908204923113833692989743844044346022145513274409131055733714533375368305142016541245866601529805574579002259952652400544387544068957290616257148796410477866075932082633788774965948739109387623822315886855160187598073018621549621474982159018487029370136985053631360388418787886900844541133653241444954500090170299675148303840618720003953091954733742746318824170995994221423019307393730560992139147088106924628904701126936312990309476859091684539266754921348155901245588215955411744028855823257142734518010778898563692782939001264327967678528179769478234613097503668660206059852327992548402478552356846456148428367419277426509102026508371439137412937436551803514140431003660056834013697624664276356284735375562266997726486256151281235965373785340321200361771431084995116520130047347872915705088883022406850461236981357347828891540010844992565260517378865245280630736548699731203145386772882903657739452896196099143098659499126347798635944421206950170061683299053839694547974835740573244049394244812067995090953716585319056802267267779408075655985109258749045594341793467682729007768786555543666267592391348042851712139843672405103972971636732189627440322437072691439185062279713105656161018046194486097087971542615616011513733359005950286642593154241265831773494018946827409581176072984922238122129222614477589501778538262714850904889660262828732390078556680935898739202857683264319381079539191044330191844024650915205111474277116386409036042029180145926876888790110289157118850644931397363333427838651025125203938242697427008983027729987246876612324025987555937718135808834894666488463514986268543193697343527430765248781092456112571995722210637007742137806761222671066523666173370731996218871462383916142873311125865925507352884111657286146843569112906175685246330701690607757458443836147309403703866087120139106752087549434017754391007786579016006209636707972872388426824780986646372774656164797686014189489283207403954400981117211858737540083228167843043682196746627682959289754)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089237316195436725927105807804674795545471617595851098838086695543373824 := by
  have h := step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))) 15789
  rw [show get s23 15789 = 115792089237316195436725927105807804674795545471617595851098838086695543373824 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H4 := by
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
  have bit8 : assign z 78 = true := by
    have eq : assign z 78 = true ↔ Seen z 13 1 := cell (x:=13) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 20 = true := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089237316195436725927105807804674795545471617595851098838086695543373824 : Nat).testBit i → i=41 ∨ i=45 ∨ i=53 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=188 ∨ i=193 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089237316195436725927105807804674795545471617595851098838086695543373824 : Nat) < 2^k := lt_of_lt_of_le (show (115792089237316195436725927105807804674795545471617595851098838086695543373824 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089237316195436725927105807804674795545471617595851098838086695543373824 : Nat).testBit i.val → i.val=41 ∨ i.val=45 ∨ i.val=53 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=188 ∨ i.val=193 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
