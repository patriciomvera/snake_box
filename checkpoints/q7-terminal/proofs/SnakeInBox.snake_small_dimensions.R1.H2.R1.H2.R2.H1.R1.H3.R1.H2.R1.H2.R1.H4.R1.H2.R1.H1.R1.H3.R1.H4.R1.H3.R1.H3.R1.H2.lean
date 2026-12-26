import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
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
def trieLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 10939834499))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827))))) (.fork (.fork (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 58638879653990817760051331))) (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (.fork (leaf 108311090339971) (leaf 108311358775427)) (.fork (leaf 90719709601923) (leaf 108311895646339))))))
def trieLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 108312969388163) (.fork (leaf 7231862348606289805445) (leaf 39033669476355))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 109410601984131)))) (.fork (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051))) (.fork (leaf 84122371432581) (.fork (leaf 110511187370117) (leaf 110511187435657))))) (.fork (.fork (.fork (leaf 7379454313395251101828) (.fork (leaf 41232558546947) (leaf 41232692764675))) (.fork (leaf 41234571812867) (.fork (leaf 111609893707907) (leaf 111610027925635)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 111611906973827) (leaf 1155085))) (.fork (.fork (leaf 81000833945388945089052676) (leaf 112710479126669)) (.fork (leaf 112710479093893) (leaf 25840603766799))))))
def trieLLLL : Replay.Store := .fork trieLLLLL trieLLLLR
def trieLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 96217938927759) (leaf 7600842263877932630150))) (.fork (leaf 7600842271574514024582) (.fork (leaf 7674566190327676371080) (leaf 7674638256168252850316)))) (.fork (.fork (leaf 7674638256168252850312) (.fork (leaf 85222285795459) (leaf 116008611373187))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 7748434236364146507923))))) (.fork (.fork (.fork (leaf 1220629) (.fork (leaf 29138736029715) (leaf 29139004465171))) (.fork (leaf 46732801122323) (.fork (leaf 29138736029701) (leaf 46730922074117)))) (.fork (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46732801122309))) (.fork (.fork (leaf 86321931657363) (leaf 117108257235091)) (.fork (leaf 117108525670547) (leaf 86321931657349))))))
def trieLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117108525670533))) (.fork (leaf 7822230218758660702340) (.fork (leaf 84023517546408279781031942) (leaf 87421443301523)))) (.fork (.fork (leaf 100615582834835) (.fork (leaf 100615985504407) (leaf 118209782161559))) (.fork (leaf 100615985488019) (.fork (leaf 118209782210711) (leaf 7895918115861830975622))))) (.fork (.fork (.fork (leaf 1253401) (.fork (leaf 84628054252196339615170568) (leaf 101715631349911))) (.fork (leaf 101715094462601) (.fork (leaf 119309428007063) (leaf 101715631349909)))) (.fork (.fork (leaf 101715094446217) (.fork (leaf 6789122479188201341064) (leaf 7969714099905612644488))) (.fork (.fork (leaf 7969822190145161576596) (leaf 7969822186296669536392)) (.fork (leaf 7969822190145161576584) (leaf 7969822190145161560200))))))
def trieLLLR : Replay.Store := .fork trieLLLRL trieLLLRR
def trieLLL : Replay.Store := .fork trieLLLL trieLLLR
def trieLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1269787) (.fork (leaf 87421711769747) (leaf 102815008792731))) (.fork (leaf 120407194837147) (.fork (leaf 102814874558611) (leaf 120409073885339)))) (.fork (.fork (leaf 102815008776339) (.fork (leaf 120409073901723) (leaf 1286173))) (.fork (leaf 103914654638235) (.fork (leaf 103914386186389) (leaf 121508719730843))))) (.fork (.fork (.fork (leaf 103914654638229) (.fork (leaf 103914386137229) (leaf 121508719730829))) (.fork (leaf 8117288054694580748428) (.fork (leaf 1302559) (leaf 52229017165839)))) (.fork (.fork (leaf 86441664369572614550798350) (.fork (leaf 122606218076311) (leaf 122608365592727))) (.fork (.fork (leaf 7010483411371519295630) (leaf 8191210140627843104918)) (.fork (leaf 8191210140627843104910) (leaf 8191210140627843072142))))))
def trieLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201))) (.fork (leaf 53330676293663) (.fork (leaf 35736342732825) (leaf 35736342700049)))) (.fork (.fork (leaf 53330676293657) (.fork (leaf 88521357631641) (leaf 123705863954589))) (.fork (leaf 123705863954585) (.fork (leaf 123705863954577) (leaf 88521223381137))))) (.fork (.fork (.fork (leaf 123705863938201) (.fork (leaf 123705863938193) (leaf 123705863905425))) (.fork (leaf 1335331) (.fork (leaf 23642117529603) (leaf 91820295217283)))) (.fork (.fork (leaf 94019318472835) (.fork (leaf 94019452690563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 8338730055520019054755)) (.fork (leaf 1351717) (leaf 29140078338083))))))
def trieLLRL : Replay.Store := .fork trieLLRLL trieLLRLR
def trieLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 55528894275619) (.fork (leaf 29140078338053) (leaf 55528894341157))) (.fork (leaf 55528894275589) (.fork (leaf 6641602578041397330052) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 100617059360931) (.fork (leaf 127005875298467) (leaf 127005875364007))) (.fork (leaf 8486285992611741450374) (.fork (leaf 1400875) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 102816082665643) (.fork (leaf 102816082649251) (leaf 129205167055019))) (.fork (leaf 129205167022243) (.fork (leaf 8633859947400709554314) (leaf 1417261)))) (.fork (.fork (leaf 33538393350181) (.fork (leaf 59926672416805) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 103915728511147) (leaf 103915460059301))))))
def trieLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 130304812884139) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870))) (.fork (leaf 91277957943850287122137102) (.fork (leaf 97318524510375) (leaf 97318524510351)))) (.fork (.fork (leaf 97318524477583) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (.fork (leaf 131403384971407) (leaf 8781505959783715651726)) (.fork (leaf 1450033) (leaf 35737416622125))))) (.fork (.fork (.fork (leaf 62125695688749) (.fork (leaf 35737416622097) (leaf 62126769446959))) (.fork (leaf 35737416605713) (.fork (leaf 62126769446957) (leaf 132503030849709)))) (.fork (.fork (leaf 132503030849681) (.fork (leaf 7084346957107568115856) (leaf 8855301943827497320616))) (.fork (.fork (leaf 63225610018867) (leaf 63225475784739)) (.fork (leaf 63225475784723) (leaf 133602945179827))))))
def trieLLRR : Replay.Store := .fork trieLLRRL trieLLRRR
def trieLLR : Replay.Store := .fork trieLLRL trieLLRR
def trieLL : Replay.Store := .fork trieLLL trieLLR
def trieLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 133603213631667) (.fork (leaf 133602945163427) (leaf 133602945163411))) (.fork (leaf 133603213598867) (.fork (leaf 1482805) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025196665124454420))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 7010591510958326464662))))) (.fork (.fork (.fork (leaf 9076653869361651925158) (.fork (leaf 9076653869361651925142) (leaf 9076626847213796245654))) (.fork (leaf 9076653869361651826838) (.fork (leaf 9076653868811560468630) (leaf 1515577)))) (.fork (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524279119897))) (.fork (.fork (leaf 66524816023577) (leaf 101717107974297)) (.fork (leaf 136901614297269) (leaf 136901614297241))))))
def trieLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9150449853405299277976) (.fork (leaf 1531963) (leaf 9224227823600260169882))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 33538661785629) (leaf 68723570810925))) (.fork (leaf 68723570745373) (.fork (leaf 103916399665325) (leaf 103916399665309))))) (.fork (.fork (.fork (leaf 103916399599773) (.fork (leaf 139100906021021) (leaf 1564735))) (.fork (leaf 69823350956091) (.fork (leaf 35738356146207) (leaf 69823350956079)))) (.fork (.fork (leaf 69823350956063) (.fork (leaf 69823216607263) (leaf 96114251522628260181950494))) (.fork (.fork (leaf 105015911309487) (leaf 105015911309471)) (.fork (leaf 140200551866551) (leaf 105015911243935))))))
def trieLRLL : Replay.Store := .fork trieLRLLL trieLRLLR
def trieLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140200551866543) (.fork (leaf 140200551866527) (leaf 105015642808479))) (.fork (leaf 140200551833775) (.fork (leaf 140200551833759) (leaf 35738356162593)))) (.fork (.fork (leaf 96716463925156082222497824) (.fork (leaf 96718788228421268288241712) (leaf 96718788228421268288241696))) (.fork (leaf 96718788228421268288176160) (.fork (leaf 96718788228420168508112928) (leaf 1613893))))) (.fork (.fork (.fork (leaf 97926090784102505085681668) (.fork (leaf 97926681079912863791333380) (leaf 117111747322053))) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (.fork (leaf 7822338331541218279556) (leaf 8412634141899923931268)) (.fork (leaf 70) (leaf 198))))))
def trieLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 5839069255) (.fork (leaf 4899528711) (leaf 6912925767))) (.fork (leaf 5839052807) (.fork (leaf 6912794631) (leaf 807167736395659413314345648134)))) (.fork (.fork (leaf 14430052551) (.fork (leaf 15503794375) (leaf 15503909063))) (.fork (.fork (leaf 14430036103) (leaf 15503777927)) (.fork (leaf 69521130762156212991049862) (leaf 1646665))))) (.fork (.fork (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 40136939708425))) (.fork (leaf 57729796874311) (.fork (leaf 57730333745223) (leaf 114912455614661)))) (.fork (.fork (leaf 119310502125765) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (.fork (leaf 119311039013063) (leaf 128107132035271)) (.fork (leaf 114912455614601) (leaf 128107668906183))))))
def trieLRLR : Replay.Store := .fork trieLRLRL trieLRLRR
def trieLRL : Replay.Store := .fork trieLRLL trieLRLR
def trieLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 119310502125705) (.fork (leaf 128106595147913) (leaf 8560262142083443753096))) (.fork (leaf 74) (.fork (leaf 202) (leaf 7181279307)))) (.fork (.fork (leaf 817072465783336024931681452042) (.fork (leaf 15772262603) (leaf 13758980235))) (.fork (leaf 14698504331) (.fork (leaf 15772246155) (leaf 70730204155725631133859978))))) (.fork (.fork (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 51132458688581))) (.fork (leaf 59929625469003) (.fork (leaf 114912724082885) (leaf 130306155323595)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (.fork (leaf 130306960629963) (leaf 130305886871693)) (.fork (leaf 8707854109071898083468) (leaf 44535523139655))))))
def trieLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 43435743043599))) (.fork (leaf 1712209) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737))) (.fork (leaf 123709085524113) (.fork (leaf 132506252353681) (leaf 63228026200147))))) (.fork (.fork (.fork (leaf 133605092925651) (.fork (leaf 133605361361107) (leaf 133604958691475))) (.fork (leaf 133605092909203) (.fork (leaf 133605361344659) (leaf 8043744303020015894674)))) (.fork (.fork (leaf 1744981) (.fork (leaf 51133264076821) (leaf 48933972254741))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))))))
def trieLRRL : Replay.Store := .fork trieLRRLL trieLRRLR
def trieLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9003002018649834406084) (.fork (leaf 8117540287063797563540) (leaf 9003002018649834406036))) (.fork (leaf 9003002018649834291348) (.fork (leaf 52232775721031) (leaf 122610110881991)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 118211661586583))) (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 9076798002144061571222))))) (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882073) (.fork (leaf 66526426865737) (leaf 66526426865689)))) (.fork (.fork (leaf 66526426767385) (.fork (leaf 103971162662587912732344344) (leaf 123709622509781))) (.fork (.fork (leaf 136903762043093) (leaf 136904298930391)) (.fork (leaf 123709622509721) (leaf 136903762043033))))))
def trieLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377)))) (.fork (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))) (.fork (.fork (leaf 52233044189259) (leaf 122610379350219)) (.fork (leaf 122610245066955) (leaf 122610245001371))))) (.fork (.fork (.fork (leaf 120410684874907) (.fork (leaf 9224371956933029675162) (leaf 1810525))) (.fork (leaf 68725718605909) (.fork (leaf 68725718605853) (leaf 68725987057749)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 68725718491165) (leaf 105180088500219139439820828))) (.fork (.fork (leaf 123709890978005) (leaf 123709890977949)) (.fork (leaf 121510733455517) (leaf 123709890928845))))))
def trieLRRR : Replay.Store := .fork trieLRRRL trieLRRRR
def trieLRR : Replay.Store := .fork trieLRRL trieLRRR
def trieLR : Replay.Store := .fork trieLRL trieLRR
def trieL : Replay.Store := .fork trieLL trieLR
def trieRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 123709890863261) (leaf 121510330736797))) (.fork (leaf 1826911) (.fork (leaf 69825498701855) (leaf 69825364451359)))) (.fork (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 140202833862875))) (.fork (leaf 123710025195679) (.fork (leaf 140202833862871) (leaf 123710025162911))))) (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 9371950412022486253726) (leaf 1843297))) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018337)))) (.fork (.fork (leaf 53332555800609) (.fork (leaf 123710025212121) (leaf 123710025212113))) (.fork (.fork (leaf 123709890896033) (leaf 9445746397716005191888)) (.fork (leaf 8302034753247350751392) (leaf 9445746397716005191840))))))
def trieRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445746397715736690848) (.fork (leaf 9445746396616225063072) (leaf 133606166798563))) (.fork (leaf 133606435234019) (.fork (leaf 133606032564387) (leaf 8634112179769926238370)))) (.fork (.fork (leaf 107598678076773038304280612) (.fork (leaf 107598678076771388835266596) (leaf 130307497681061))) (.fork (leaf 134706081112293) (.fork (leaf 134705812644005) (leaf 134706081079493))))) (.fork (.fork (.fork (leaf 134706081079461) (.fork (leaf 9003074085041039229124) (leaf 9003074085041039229092))) (.fork (leaf 8707908163813707907236) (.fork (leaf 9003074083391570215076) (leaf 9003074085041038983332)))) (.fork (.fork (leaf 61029942616135) (.fork (leaf 131407277777095) (leaf 135805324288199))) (.fork (.fork (leaf 128108608413863) (leaf 131407143526599)) (.fork (leaf 135805726941383) (leaf 131407143297191))))))
def trieRLLL : Replay.Store := .fork trieRLLLL trieRLLLR
def trieRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9076870068535266394278) (.fork (leaf 1908841) (leaf 62129454243941))) (.fork (leaf 66527500755045) (.fork (leaf 66528037642343) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 66527500738633) (leaf 66528037642313))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 132506789404901) (leaf 136904835916005))))) (.fork (.fork (.fork (leaf 136905372803303) (.fork (leaf 136905372803301) (leaf 132506789388489))) (.fork (leaf 136904835899593) (.fork (leaf 136905372803273) (leaf 9150666052579047833768)))) (.fork (.fork (leaf 61030211084363) (.fork (leaf 61030076604459) (leaf 138004616011979))) (.fork (.fork (leaf 130307900137643) (leaf 131407411962059)) (.fork (leaf 131407411765419) (leaf 129207851638955))))))
def trieRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9224444023324234498218) (.fork (leaf 1941613) (leaf 68726792478821))) (.fork (leaf 68726792478765) (.fork (leaf 68727060930661) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 68726792429645) (leaf 68726792429613))) (.fork (.fork (leaf 68726792233005) (leaf 132507057873125)) (.fork (leaf 132507057873069) (leaf 130307900350637))))) (.fork (.fork (.fork (leaf 132507057823949) (.fork (leaf 132507057627309) (leaf 9298240007368016167116))) (.fork (leaf 9298240007368016167084) (.fork (leaf 9298240007368015970476) (leaf 9298226494919463764140)))) (.fork (.fork (leaf 9298240007367613317292) (.fork (leaf 1957999) (leaf 69826572574827))) (.fork (.fork (leaf 69826572574767) (leaf 69826438324271)) (.fork (leaf 69826438291503) (leaf 110620845065368920025317422))))))
def trieRLLR : Replay.Store := .fork trieRLLRL trieRLLRR
def trieRLL : Replay.Store := .fork trieRLLL trieRLLR
def trieRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140203907735787) (.fork (leaf 132507192090799) (leaf 140203907735783))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735727) (leaf 140203773485287)))) (.fork (.fork (leaf 140203773485231) (.fork (leaf 140203773452463) (leaf 9372026984762366017742))) (.fork (leaf 8855513644349823500462) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 62129856946225) (.fork (leaf 62129856913457) (leaf 62129722695729))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 9445818464107210014928))) (.fork (.fork (leaf 9445818464107210014896) (leaf 8892402629997261095088)) (.fork (leaf 9445818464107209818288) (leaf 9445818464106941382832))))))
def trieRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 9445818463007429755056) (.fork (leaf 114) (leaf 242))) (.fork (leaf 7986913395) (.fork (leaf 8255348851) (leaf 7852679219)))) (.fork (.fork (leaf 8255365235) (.fork (leaf 7986896979) (leaf 7986896947))) (.fork (leaf 8255332451) (.fork (leaf 8255332435) (leaf 8255332403))))) (.fork (.fork (.fork (leaf 7718330419) (.fork (leaf 7718199347) (leaf 16577896691))) (.fork (leaf 16443662563) (.fork (leaf 16443662547) (leaf 16443662515)))) (.fork (.fork (leaf 16846348531) (.fork (leaf 16577880291) (leaf 16577880275))) (.fork (.fork (leaf 16577880243) (leaf 16846315731)) (.fork (leaf 16846315699) (leaf 16309313747))))))
def trieRLRL : Replay.Store := .fork trieRLRLL trieRLRLR
def trieRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 75566940623010503428030642) (.fork (leaf 2007157) (leaf 68727597867123))) (.fork (leaf 66528306159717) (.fork (leaf 66528306159701) (leaf 66528306159669)))) (.fork (.fork (leaf 68727329415269) (.fork (leaf 68727329415253) (leaf 68727329415221))) (.fork (leaf 64329148571701) (.fork (leaf 64329148440629) (leaf 139104933028083))))) (.fork (.fork (.fork (leaf 136905641320677) (.fork (leaf 136905641320661) (leaf 136905641320629))) (.fork (leaf 139104664576213) (.fork (leaf 134706483732693) (leaf 9298276040562678857908)))) (.fork (.fork (leaf 2023543) (.fork (leaf 69827109511283) (leaf 66528440377447))) (.fork (.fork (leaf 66528440377431) (leaf 66528440377399)) (.fork (leaf 69826975260759) (leaf 140204444672243))))))
def trieRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 136905775538407) (.fork (leaf 136905775538391) (leaf 136905775538359))) (.fork (leaf 140204310421735) (.fork (leaf 140204310421719) (leaf 140204310421687)))) (.fork (.fork (leaf 135805995376823) (.fork (leaf 135805995245751) (leaf 2039929))) (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))) (.fork (.fork (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136905641107641))) (.fork (leaf 9445854497302812360920) (.fork (leaf 9445854497302812360888) (leaf 9445854497302812229816)))) (.fork (.fork (leaf 9445854497302006923448) (.fork (leaf 9445854496202495295672) (leaf 2056315))) (.fork (.fork (leaf 69827377979507) (leaf 68727732068459)) (.fork (leaf 68727732068443) (leaf 139105067229371))))))
def trieRLRR : Replay.Store := .fork trieRLRRL trieRLRRR
def trieRLR : Replay.Store := .fork trieRLRL trieRLRR
def trieRL : Replay.Store := .fork trieRLL trieRLR
def trieRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 140204578857179) (.fork (leaf 140204578857147) (leaf 138005018665147))) (.fork (leaf 138005018534075) (.fork (leaf 2072701) (leaf 114852675792889672658419772)))) (.fork (.fork (leaf 114852675792889672658288700) (.fork (leaf 114852675792889672121417788) (leaf 114852565098911132447113276))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 115457138711704186634747998) (leaf 115457138711704186634747966))))) (.fork (.fork (.fork (leaf 115457138711704186634616894) (.fork (leaf 115457138711704186097745982) (leaf 115457138711701987074490430))) (.fork (leaf 9445881521099734106334) (.fork (leaf 9445881521099734106302) (leaf 9445881521099733975230)))) (.fork (.fork (leaf 9445881521099197104318) (.fork (leaf 9445881518900173848766) (leaf 9408965512754617893054))) (.fork (.fork (leaf 70927023841401) (leaf 70927023841393)) (.fork (leaf 70927023841345) (leaf 70927023808625))))))
def trieRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 70927023808609) (.fork (leaf 70927023808577) (leaf 70927023743041))) (.fork (leaf 70927023611969) (.fork (leaf 70926889590881) (leaf 70926889590849)))) (.fork (.fork (leaf 70926889525313) (.fork (leaf 70926621089857) (leaf 3162371))) (.fork (leaf 3187075) (.fork (leaf 3195139) (leaf 3227907))))) (.fork (.fork (.fork (leaf 3252619) (.fork (leaf 3260675) (leaf 3285391))) (.fork (leaf 3326211) (.fork (leaf 3350935) (leaf 3416479)))) (.fork (.fork (leaf 3449251) (.fork (leaf 3482023) (leaf 3514795))) (.fork (.fork (leaf 3547567) (leaf 3178765)) (.fork (leaf 3244301) (leaf 3244303))))))
def trieRRLL : Replay.Store := .fork trieRRLLL trieRRLLR
def trieRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3277079) (.fork (leaf 3522841) (leaf 3359007))) (.fork (leaf 3309863) (.fork (leaf 3326247) (leaf 3244331)))) (.fork (.fork (leaf 3391789) (.fork (leaf 3440941) (leaf 3457325))) (.fork (leaf 3408175) (.fork (leaf 3457327) (leaf 3391797))))) (.fork (.fork (.fork (leaf 3424565) (.fork (leaf 3473717) (leaf 3506485))) (.fork (leaf 3522869) (.fork (leaf 3309887) (leaf 3350935)))) (.fork (.fork (leaf 3375425) (.fork (leaf 3408193) (leaf 3440961))) (.fork (.fork (leaf 3522881) (leaf 3547567)) (.fork (leaf 3178821) (leaf 3342661))))))
def trieRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3162439) (.fork (leaf 3211591) (leaf 3227975))) (.fork (leaf 3293511) (.fork (leaf 3342663) (leaf 3162443)))) (.fork (.fork (leaf 3195211) (.fork (leaf 3244363) (leaf 3260747))) (.fork (.fork (leaf 3293515) (leaf 3342667)) (.fork (leaf 3178833) (leaf 3244369))))) (.fork (.fork (.fork (leaf 3391829) (.fork (leaf 3424597) (leaf 3490133))) (.fork (leaf 3178841) (.fork (leaf 3178845) (leaf 3211615)))) (.fork (.fork (leaf 3244383) (.fork (leaf 3277151) (leaf 3318163))) (.fork (.fork (leaf 3391845) (leaf 3424613)) (.fork (leaf 3457381) (leaf 3178857))))))
def trieRRLR : Replay.Store := .fork trieRRLRL trieRRLRR
def trieRRL : Replay.Store := .fork trieRRLL trieRRLR
def trieRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3309929) (.fork (leaf 3244399) (leaf 3285391))) (.fork (leaf 3309935) (.fork (leaf 3408241) (leaf 3441009)))) (.fork (.fork (leaf 3457393) (.fork (leaf 3482023) (leaf 3539313))) (.fork (leaf 3252619) (.fork (leaf 3375481) (leaf 3408249))))) (.fork (.fork (.fork (leaf 3424633) (.fork (leaf 3449251) (leaf 3539321))) (.fork (leaf 3187075) (.fork (leaf 3219847) (leaf 3375485)))) (.fork (.fork (leaf 3391869) (.fork (leaf 3416479) (leaf 3441021))) (.fork (.fork (leaf 3473789) (leaf 3539325)) (.fork (leaf 3359103) (leaf 3383707))))))
def trieRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 3408255) (.fork (leaf 67) (leaf 195))) (.fork (leaf 90119) (.fork (leaf 10201653272) (leaf 11274616839)))) (.fork (.fork (leaf 11275395112) (.fork (leaf 16107044871) (leaf 16107233392))) (.fork (leaf 16643981319) (.fork (leaf 16912449543) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 10604339230) (.fork (leaf 11274616843) (leaf 11275427880))) (.fork (leaf 11678081070) (.fork (leaf 16107044875) (leaf 16643981323)))) (.fork (.fork (leaf 16912449547) (.fork (leaf 83572547584016) (leaf 92368640737296))) (.fork (.fork (leaf 98965710602256) (leaf 125353990062096)) (.fork (leaf 92369177608216) (leaf 95667712540696))))))
def trieRRRL : Replay.Store := .fork trieRRRLL trieRRRLR
def trieRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (leaf 98966247473176) (.fork (leaf 105563317338136) (leaf 125354526933016))) (.fork (leaf 131951596797976) (.fork (leaf 136349643374616) (leaf 139648178307096)))) (.fork (.fork (leaf 92369580261406) (.fork (leaf 95668115193886) (leaf 98966650126366))) (.fork (leaf 105563719991326) (.fork (leaf 136350046027806) (leaf 138549069316126))))) (.fork (.fork (.fork (leaf 139648580960286) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 105564391079976) (.fork (leaf 11274936360) (leaf 13892911144)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 125355600674856) (leaf 131952670539816))) (.fork (.fork (leaf 136350717116456) (leaf 138549740404776)) (.fork (leaf 139649252048936) (leaf 98967723868206))))))
def trieRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (leaf 105564793733166) (.fork (leaf 125356003328046) (leaf 139649654702126))) (.fork (leaf 105565196386356) (.fork (leaf 12080242740) (leaf 116560312827956)))) (.fork (.fork (leaf 125356405981236) (.fork (leaf 131953475846196) (leaf 136351522422836))) (.fork (.fork (leaf 138550545711156) (leaf 139650057355316)) (.fork (leaf 131954281152576) (leaf 136352327729216))))) (.fork (.fork (.fork (leaf 138551351017536) (.fork (leaf 139650862661696) (leaf 16107044943))) (.fork (leaf 16107823216) (.fork (leaf 16643981391) (leaf 16912449615)))) (.fork (.fork (leaf 125358553464916) (.fork (leaf 138553766936676) (leaf 136355548954736))) (.fork (.fork (leaf 138554572243056) (leaf 138555109113976)) (.fork (leaf 139654620758136) (leaf 139654889193596))))))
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
  ⟨⟨⟨⟨(m.pinC 0 0 (by decide)),⟨(m.pinC 0 1 (by decide)),(m.upC 0 0 [1, 2] (by decide))⟩⟩,⟨(m.upC 0 0 [2, 8] (by decide)),⟨(m.upC 0 0 [2, 16] (by decide)),(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨(m.upC 0 1 [1, 2] (by decide)),⟨(m.upC 0 1 [1, 4] (by decide)),(m.upC 0 1 [1, 16] (by decide))⟩⟩,⟨(m.upC 0 1 [2, 8] (by decide)),⟨(m.upC 0 1 [2, 16] (by decide)),(m.upC 0 1 [4, 8] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 0 1 [4, 16] (by decide)),⟨(m.upC 0 1 [8, 16] (by decide)),(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨(m.upC 1 0 [0, 5, 9] (by decide)),⟨(m.upC 1 0 [0, 5, 33] (by decide)),(m.upC 1 0 [0, 9, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 1 0 [0, 9, 33] (by decide)),⟨(m.upC 1 0 [0, 17, 33] (by decide)),(m.upC 1 1 [0, 3, 9] (by decide))⟩⟩,⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)),(m.upC 1 1 [0, 5, 33] (by decide))⟩,⟨(m.upC 1 1 [0, 9, 17] (by decide)),(m.upC 1 1 [0, 9, 33] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLLR :=
  ⟨⟨⟨⟨(m.upC 1 1 [0, 17, 33] (by decide)),⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)),(m.upC 2 0 [0, 6, 34] (by decide))⟩⟩,⟨(m.upC 2 0 [0, 10, 34] (by decide)),⟨(m.upC 2 0 [0, 18, 34] (by decide)),(m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 2 1 [0, 6, 34] (by decide)),⟨(m.upC 2 1 [0, 10, 34] (by decide)),(m.upC 2 1 [0, 18, 34] (by decide))⟩⟩,⟨(m.upC 3 1 [1, 7, 11] (by decide)),⟨(m.upC 3 1 [1, 11, 35] (by decide)),(m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)),⟨(m.upC 4 0 [5, 0, 36] (by decide)),(m.upC 4 0 [6, 0, 36] (by decide))⟩⟩,⟨(m.upC 4 0 [0, 20, 36] (by decide)),⟨(m.upC 4 1 [5, 0, 36] (by decide)),(m.upC 4 1 [6, 0, 36] (by decide))⟩⟩⟩,⟨⟨(m.upC 4 1 [0, 12, 36] (by decide)),⟨(m.upC 4 1 [0, 20, 36] (by decide)),(m.sepC 5 (by decide))⟩⟩,⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)),(m.upC 5 1 [7, 13, 37] (by decide))⟩,⟨(m.upC 5 1 [1, 13, 37] (by decide)),(m.upC 6 0 [7, 14, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLL :=
  ⟨linkRootsLLLLL m,linkRootsLLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRL :=
  ⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)),⟨(m.upC 6 1 [7, 14, 22] (by decide)),(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩,⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)),⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)),(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩⟩,⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)),⟨(m.upC 8 1 [10, 12, 0] (by decide)),(m.upC 8 1 [10, 0, 40] (by decide))⟩⟩,⟨(m.upC 8 1 [12, 0, 24] (by decide)),⟨(m.upC 8 1 [12, 0, 40] (by decide)),(m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 9 (by decide)),⟨(m.upC 9 0 [8, 11, 25] (by decide)),(m.upC 9 0 [8, 13, 25] (by decide))⟩⟩,⟨(m.upC 9 0 [8, 25, 41] (by decide)),⟨(m.upC 9 0 [11, 1, 25] (by decide)),(m.upC 9 0 [11, 1, 41] (by decide))⟩⟩⟩,⟨⟨(m.upC 9 0 [11, 25, 41] (by decide)),⟨(m.upC 9 0 [13, 1, 25] (by decide)),(m.upC 9 0 [1, 25, 41] (by decide))⟩⟩,⟨⟨(m.upC 9 1 [8, 11, 13] (by decide)),(m.upC 9 1 [8, 11, 41] (by decide))⟩,⟨(m.upC 9 1 [8, 13, 41] (by decide)),(m.upC 9 1 [11, 13, 1] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLRR :=
  ⟨⟨⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)),⟨(m.upC 9 1 [11, 13, 41] (by decide)),(m.upC 9 1 [13, 1, 41] (by decide))⟩⟩,⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)),⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)),(m.upC 10 1 [11, 8, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 10 1 [11, 8, 26] (by decide)),⟨(m.upC 10 1 [11, 14, 26] (by decide)),(m.upC 10 1 [11, 26, 42] (by decide))⟩⟩,⟨(m.upC 10 1 [8, 14, 26] (by decide)),⟨(m.upC 10 1 [14, 26, 42] (by decide)),(m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 11 (by decide)),⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)),(m.upC 11 1 [10, 15, 27] (by decide))⟩⟩,⟨(m.upC 11 1 [10, 3, 27] (by decide)),⟨(m.upC 11 1 [10, 27, 43] (by decide)),(m.upC 11 1 [9, 15, 27] (by decide))⟩⟩⟩,⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)),⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)),(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩,⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)),(m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))⟩,⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)),(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLLR :=
  ⟨linkRootsLLLRL m,linkRootsLLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLL :=
  ⟨linkRootsLLLL m,linkRootsLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLL :=
  ⟨⟨⟨⟨(m.sepC 12 (by decide)),⟨(m.upC 12 1 [13, 14, 8] (by decide)),(m.upC 12 1 [13, 14, 28] (by decide))⟩⟩,⟨(m.upC 12 1 [13, 14, 44] (by decide)),⟨(m.upC 12 1 [13, 8, 28] (by decide)),(m.upC 12 1 [13, 28, 44] (by decide))⟩⟩⟩,⟨⟨(m.upC 12 1 [14, 8, 28] (by decide)),⟨(m.upC 12 1 [14, 28, 44] (by decide)),(m.sepC 13 (by decide))⟩⟩,⟨(m.upC 13 1 [12, 15, 29] (by decide)),⟨(m.upC 13 1 [12, 9, 29] (by decide)),(m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 13 1 [15, 9, 29] (by decide)),⟨(m.upC 13 1 [9, 5, 29] (by decide)),(m.upC 13 1 [5, 29, 45] (by decide))⟩⟩,⟨(m.lowC 13 1 [12, 15, 9, 5, 45] (by decide)),⟨(m.sepC 14 (by decide)),(m.upC 14 0 [15, 6, 46] (by decide))⟩⟩⟩,⟨⟨(m.lowC 14 0 [15, 12, 6, 30, 46] (by decide)),⟨(m.upC 14 1 [12, 10, 46] (by decide)),(m.upC 14 1 [10, 30, 46] (by decide))⟩⟩,⟨⟨(m.lowC 14 1 [15, 12, 10, 6, 30] (by decide)),(m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))⟩,⟨(m.lowC 14 1 [15, 12, 6, 30, 46] (by decide)),(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRLR :=
  ⟨⟨⟨⟨(m.sepC 15 (by decide)),⟨(m.upC 15 0 [14, 11, 31] (by decide)),(m.upC 15 0 [14, 7, 31] (by decide))⟩⟩,⟨(m.upC 15 0 [14, 31, 47] (by decide)),⟨(m.upC 15 0 [13, 11, 31] (by decide)),(m.upC 15 0 [11, 7, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 15 0 [11, 31, 47] (by decide)),⟨(m.upC 15 1 [14, 13, 11] (by decide)),(m.upC 15 1 [14, 13, 47] (by decide))⟩⟩,⟨(m.upC 15 1 [14, 11, 47] (by decide)),⟨(m.upC 15 1 [14, 7, 47] (by decide)),(m.upC 15 1 [13, 11, 7] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 15 1 [13, 11, 47] (by decide)),⟨(m.upC 15 1 [13, 7, 47] (by decide)),(m.upC 15 1 [11, 7, 47] (by decide))⟩⟩,⟨(m.sepC 16 (by decide)),⟨(m.upC 16 0 [18, 20, 0] (by decide)),(m.upC 16 1 [17, 18, 0] (by decide))⟩⟩⟩,⟨⟨(m.upC 16 1 [17, 20, 0] (by decide)),⟨(m.upC 16 1 [18, 20, 0] (by decide)),(m.upC 16 1 [18, 0, 48] (by decide))⟩⟩,⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)),(m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))⟩,⟨(m.sepC 17 (by decide)),(m.upC 17 0 [16, 21, 25] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRL :=
  ⟨linkRootsLLRLL m,linkRootsLLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRL :=
  ⟨⟨⟨⟨(m.upC 17 0 [16, 25, 49] (by decide)),⟨(m.upC 17 0 [21, 25, 1] (by decide)),(m.upC 17 0 [21, 25, 49] (by decide))⟩⟩,⟨(m.upC 17 0 [25, 1, 49] (by decide)),⟨(m.lowC 17 1 [16, 19, 21, 25, 1] (by decide)),(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩,⟨⟨(m.upC 18 1 [16, 22, 26] (by decide)),⟨(m.upC 18 1 [16, 26, 50] (by decide)),(m.upC 18 1 [22, 26, 50] (by decide))⟩⟩,⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)),⟨(m.sepC 20 (by decide)),(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 20 1 [21, 22, 28] (by decide)),⟨(m.upC 20 1 [22, 16, 28] (by decide)),(m.upC 20 1 [22, 28, 52] (by decide))⟩⟩,⟨(m.upC 20 1 [16, 28, 52] (by decide)),⟨(m.lowC 20 1 [21, 22, 16, 4, 52] (by decide)),(m.sepC 21 (by decide))⟩⟩⟩,⟨⟨(m.upC 21 0 [23, 17, 29] (by decide)),⟨(m.upC 21 0 [23, 17, 53] (by decide)),(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩,⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)),(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩,⟨(m.upC 21 1 [20, 23, 29] (by decide)),(m.upC 21 1 [20, 17, 29] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLLRRR :=
  ⟨⟨⟨⟨(m.upC 21 1 [20, 29, 53] (by decide)),⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)),(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩,⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)),⟨(m.upC 22 1 [23, 20, 18] (by decide)),(m.upC 22 1 [23, 20, 6] (by decide))⟩⟩⟩,⟨⟨(m.upC 22 1 [23, 18, 6] (by decide)),⟨(m.upC 22 1 [20, 18, 6] (by decide)),(m.upC 22 1 [20, 18, 54] (by decide))⟩⟩,⟨⟨(m.upC 22 1 [20, 6, 54] (by decide)),(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩,⟨(m.sepC 23 (by decide)),(m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 23 0 [22, 21, 55] (by decide)),⟨(m.upC 23 0 [22, 31, 7] (by decide)),(m.upC 23 0 [22, 31, 55] (by decide))⟩⟩,⟨(m.upC 23 0 [21, 31, 7] (by decide)),⟨(m.upC 23 0 [21, 31, 55] (by decide)),(m.upC 23 1 [22, 21, 55] (by decide))⟩⟩⟩,⟨⟨(m.upC 23 1 [22, 7, 55] (by decide)),⟨(m.lowC 23 1 [22, 21, 19, 31, 7] (by decide)),(m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))⟩⟩,⟨⟨(m.upC 24 0 [25, 26, 56] (by decide)),(m.upC 24 0 [25, 16, 56] (by decide))⟩,⟨(m.upC 24 0 [25, 8, 56] (by decide)),(m.upC 24 1 [25, 26, 56] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 24 1 [26, 28, 56] (by decide)),⟨(m.upC 24 1 [26, 16, 56] (by decide)),(m.upC 24 1 [26, 8, 56] (by decide))⟩⟩,⟨(m.upC 24 1 [28, 8, 56] (by decide)),⟨(m.sepC 25 (by decide)),(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩,⟨⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)),⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)),(m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))⟩⟩,⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)),⟨(m.sepC 26 (by decide)),(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)),⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)),(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩,⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)),⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)),(m.sepC 27 (by decide))⟩⟩⟩,⟨⟨(m.upC 27 0 [25, 31, 11] (by decide)),⟨(m.upC 27 0 [25, 31, 59] (by decide)),(m.upC 27 0 [25, 11, 59] (by decide))⟩⟩,⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)),(m.upC 27 1 [26, 25, 11] (by decide))⟩,⟨(m.upC 27 1 [26, 25, 59] (by decide)),(m.upC 27 1 [26, 11, 59] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLLR :=
  ⟨⟨⟨⟨(m.lowC 27 1 [25, 31, 19, 11, 59] (by decide)),⟨(m.sepC 28 (by decide)),(m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))⟩⟩,⟨(m.sepC 29 (by decide)),⟨(m.upC 29 0 [31, 25, 21] (by decide)),(m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)),⟨(m.upC 29 0 [25, 21, 13] (by decide)),(m.upC 29 0 [25, 21, 61] (by decide))⟩⟩,⟨(m.upC 29 0 [21, 13, 61] (by decide)),⟨(m.upC 29 1 [28, 25, 21] (by decide)),(m.upC 29 1 [28, 25, 13] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 29 1 [28, 21, 13] (by decide)),⟨(m.upC 29 1 [28, 13, 61] (by decide)),(m.sepC 30 (by decide))⟩⟩,⟨(m.upC 30 0 [31, 28, 62] (by decide)),⟨(m.upC 30 0 [31, 22, 14] (by decide)),(m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)),⟨(m.upC 30 0 [22, 14, 62] (by decide)),(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))⟩⟩,⟨⟨(m.upC 30 1 [28, 26, 22] (by decide)),(m.upC 30 1 [28, 26, 14] (by decide))⟩,⟨(m.upC 30 1 [28, 26, 62] (by decide)),(m.upC 30 1 [28, 22, 14] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLL :=
  ⟨linkRootsLRLLL m,linkRootsLRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRL :=
  ⟨⟨⟨⟨(m.upC 30 1 [28, 22, 62] (by decide)),⟨(m.upC 30 1 [28, 14, 62] (by decide)),(m.upC 30 1 [26, 22, 14] (by decide))⟩⟩,⟨(m.upC 30 1 [26, 22, 62] (by decide)),⟨(m.upC 30 1 [26, 14, 62] (by decide)),(m.upC 31 0 [30, 23, 15] (by decide))⟩⟩⟩,⟨⟨(m.lowC 31 0 [30, 29, 27, 23, 15] (by decide)),⟨(m.lowC 31 0 [30, 29, 27, 23, 63] (by decide)),(m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))⟩⟩,⟨(m.lowC 31 0 [30, 29, 23, 15, 63] (by decide)),⟨(m.lowC 31 0 [29, 27, 23, 15, 63] (by decide)),(m.sepC 33 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 33 0 [32, 35, 37, 41, 1] (by decide)),⟨(m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)),(m.upC 33 1 [35, 37, 41] (by decide))⟩⟩,⟨(m.upC 33 1 [35, 37, 49] (by decide)),⟨(m.upC 33 1 [35, 37, 1] (by decide)),(m.upC 33 1 [35, 41, 49] (by decide))⟩⟩⟩,⟨⟨(m.upC 33 1 [35, 49, 1] (by decide)),⟨(m.upC 33 1 [37, 41, 1] (by decide)),(m.upC 33 1 [41, 49, 1] (by decide))⟩⟩,⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)),(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩,⟨(m.pinC 34 0 (by decide)),(m.pinC 34 1 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLRR :=
  ⟨⟨⟨⟨(m.upC 34 0 [35, 42] (by decide)),⟨(m.upC 34 0 [35, 2] (by decide)),(m.upC 34 0 [42, 50] (by decide))⟩⟩,⟨(m.upC 34 0 [42, 2] (by decide)),⟨(m.upC 34 0 [50, 2] (by decide)),(m.lowC 34 0 [35, 32, 38, 42, 50, 2] (by decide))⟩⟩⟩,⟨⟨(m.upC 34 1 [35, 42] (by decide)),⟨(m.upC 34 1 [35, 50] (by decide)),(m.upC 34 1 [42, 50] (by decide))⟩⟩,⟨⟨(m.upC 34 1 [42, 2] (by decide)),(m.upC 34 1 [50, 2] (by decide))⟩,⟨(m.lowC 34 1 [35, 32, 38, 42, 50, 2] (by decide)),(m.sepC 35 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 35 0 [34, 33, 43] (by decide)),⟨(m.upC 35 0 [34, 33, 51] (by decide)),(m.upC 35 0 [34, 33, 3] (by decide))⟩⟩,⟨(m.upC 35 0 [34, 39, 51] (by decide)),⟨(m.upC 35 0 [34, 43, 51] (by decide)),(m.upC 35 1 [34, 33, 39] (by decide))⟩⟩⟩,⟨⟨(m.upC 35 1 [34, 33, 43] (by decide)),⟨(m.upC 35 1 [34, 33, 51] (by decide)),(m.upC 35 1 [34, 33, 3] (by decide))⟩⟩,⟨⟨(m.upC 35 1 [34, 39, 43] (by decide)),(m.upC 35 1 [34, 39, 51] (by decide))⟩,⟨(m.upC 35 1 [34, 39, 3] (by decide)),(m.upC 35 1 [34, 43, 51] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRLR :=
  ⟨linkRootsLRLRL m,linkRootsLRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRL :=
  ⟨linkRootsLRLL m,linkRootsLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLL :=
  ⟨⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)),⟨(m.upC 35 1 [34, 51, 3] (by decide)),(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))⟩⟩,⟨(m.pinC 36 0 (by decide)),⟨(m.pinC 36 1 (by decide)),(m.upC 36 0 [37, 52] (by decide))⟩⟩⟩,⟨⟨(m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide)),⟨(m.upC 36 1 [37, 52] (by decide)),(m.upC 36 1 [37, 4] (by decide))⟩⟩,⟨(m.upC 36 1 [44, 4] (by decide)),⟨(m.upC 36 1 [52, 4] (by decide)),(m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 37 (by decide)),⟨(m.upC 37 0 [36, 39, 33] (by decide)),(m.upC 37 0 [36, 33, 45] (by decide))⟩⟩,⟨(m.upC 37 0 [36, 45, 53] (by decide)),⟨(m.upC 37 1 [36, 39, 33] (by decide)),(m.upC 37 1 [36, 39, 53] (by decide))⟩⟩⟩,⟨⟨(m.upC 37 1 [36, 33, 45] (by decide)),⟨(m.upC 37 1 [36, 33, 53] (by decide)),(m.upC 37 1 [36, 33, 5] (by decide))⟩⟩,⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)),(m.upC 37 1 [36, 53, 5] (by decide))⟩,⟨(m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)),(m.upC 38 0 [39, 36, 34] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRLR :=
  ⟨⟨⟨⟨(m.upC 38 0 [36, 34, 46] (by decide)),⟨(m.upC 38 0 [36, 34, 54] (by decide)),(m.upC 38 0 [36, 34, 6] (by decide))⟩⟩,⟨(m.sepC 39 (by decide)),⟨(m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)),(m.upC 39 1 [37, 35, 47] (by decide))⟩⟩⟩,⟨⟨(m.upC 39 1 [37, 35, 55] (by decide)),⟨(m.upC 39 1 [37, 47, 55] (by decide)),(m.upC 39 1 [35, 47, 55] (by decide))⟩⟩,⟨(m.upC 39 1 [35, 47, 7] (by decide)),⟨(m.upC 39 1 [47, 55, 7] (by decide)),(m.upC 40 0 [41, 44, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 40 1 [41, 42, 56] (by decide)),⟨(m.upC 40 1 [41, 44, 56] (by decide)),(m.upC 40 1 [41, 56, 8] (by decide))⟩⟩,⟨(m.upC 40 1 [42, 56, 8] (by decide)),⟨(m.upC 40 1 [44, 56, 8] (by decide)),(m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))⟩⟩⟩,⟨⟨(m.sepC 41 (by decide)),⟨(m.upC 41 0 [43, 45, 9] (by decide)),(m.upC 41 0 [43, 33, 9] (by decide))⟩⟩,⟨⟨(m.upC 41 0 [45, 33, 9] (by decide)),(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))⟩,⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)),(m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRL :=
  ⟨linkRootsLRRLL m,linkRootsLRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRL :=
  ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)),⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)),(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩⟩,⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)),⟨(m.upC 42 0 [43, 46, 34] (by decide)),(m.upC 42 1 [43, 46, 34] (by decide))⟩⟩⟩,⟨⟨(m.upC 42 1 [43, 34, 10] (by decide)),⟨(m.upC 42 1 [40, 46, 34] (by decide)),(m.upC 42 1 [40, 34, 10] (by decide))⟩⟩,⟨(m.upC 42 1 [46, 34, 10] (by decide)),⟨(m.upC 42 1 [34, 58, 10] (by decide)),(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.sepC 43 (by decide)),⟨(m.upC 43 0 [42, 41, 59] (by decide)),(m.upC 43 0 [42, 41, 11] (by decide))⟩⟩,⟨(m.upC 43 0 [42, 59, 11] (by decide)),⟨(m.upC 43 0 [41, 35, 59] (by decide)),(m.upC 43 0 [41, 59, 11] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 0 [35, 59, 11] (by decide)),⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)),(m.upC 43 1 [42, 41, 47] (by decide))⟩⟩,⟨⟨(m.upC 43 1 [42, 41, 59] (by decide)),(m.upC 43 1 [42, 47, 59] (by decide))⟩,⟨(m.upC 43 1 [42, 47, 11] (by decide)),(m.upC 43 1 [42, 59, 11] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsLRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieLRRRR :=
  ⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)),⟨(m.upC 43 1 [41, 47, 59] (by decide)),(m.upC 43 1 [41, 47, 11] (by decide))⟩⟩,⟨(m.upC 43 1 [41, 35, 59] (by decide)),⟨(m.upC 43 1 [41, 59, 11] (by decide)),(m.upC 43 1 [47, 35, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)),⟨(m.upC 43 1 [47, 59, 11] (by decide)),(m.upC 43 1 [35, 59, 11] (by decide))⟩⟩,⟨⟨(m.upC 44 0 [45, 46, 36] (by decide)),(m.upC 44 1 [45, 46, 36] (by decide))⟩,⟨(m.upC 44 1 [46, 40, 36] (by decide)),(m.upC 44 1 [46, 36, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 44 1 [40, 36, 12] (by decide)),⟨(m.lowC 44 1 [45, 46, 40, 60, 12] (by decide)),(m.sepC 45 (by decide))⟩⟩,⟨(m.upC 45 0 [44, 41, 61] (by decide)),⟨(m.upC 45 0 [44, 61, 13] (by decide)),(m.upC 45 0 [47, 41, 61] (by decide))⟩⟩⟩,⟨⟨(m.upC 45 0 [41, 37, 61] (by decide)),⟨(m.upC 45 0 [37, 61, 13] (by decide)),(m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))⟩⟩,⟨⟨(m.upC 45 1 [44, 47, 41] (by decide)),(m.upC 45 1 [44, 47, 13] (by decide))⟩,⟨(m.upC 45 1 [44, 41, 13] (by decide)),(m.upC 45 1 [47, 41, 37] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)),⟨(m.upC 45 1 [47, 37, 13] (by decide)),(m.upC 45 1 [41, 37, 13] (by decide))⟩⟩,⟨(m.sepC 46 (by decide)),⟨(m.upC 46 0 [47, 62, 14] (by decide)),(m.upC 46 0 [44, 62, 14] (by decide))⟩⟩⟩,⟨⟨(m.upC 46 0 [42, 62, 14] (by decide)),⟨(m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)),(m.upC 46 1 [47, 44, 62] (by decide))⟩⟩,⟨(m.upC 46 1 [47, 44, 14] (by decide)),⟨(m.upC 46 1 [47, 42, 62] (by decide)),(m.upC 46 1 [47, 42, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)),⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)),(m.sepC 47 (by decide))⟩⟩,⟨(m.upC 47 0 [46, 45, 43] (by decide)),⟨(m.upC 47 0 [46, 45, 15] (by decide)),(m.upC 47 0 [46, 43, 15] (by decide))⟩⟩⟩,⟨⟨(m.upC 47 0 [45, 43, 15] (by decide)),⟨(m.upC 47 1 [46, 45, 43] (by decide)),(m.upC 47 1 [46, 45, 39] (by decide))⟩⟩,⟨⟨(m.upC 47 1 [45, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))⟩,⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)),(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLLR :=
  ⟨⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)),⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)),(m.upC 48 1 [49, 50, 56] (by decide))⟩⟩,⟨(m.upC 48 1 [49, 52, 56] (by decide)),⟨(m.upC 48 1 [49, 56, 16] (by decide)),(m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))⟩⟩⟩,⟨⟨(m.lowC 49 0 [48, 51, 53, 57, 17] (by decide)),⟨(m.lowC 49 0 [48, 53, 57, 33, 17] (by decide)),(m.upC 49 1 [48, 53, 17] (by decide))⟩⟩,⟨(m.upC 49 1 [51, 53, 57] (by decide)),⟨(m.upC 49 1 [51, 57, 17] (by decide)),(m.upC 49 1 [53, 57, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 49 1 [53, 57, 17] (by decide)),⟨(m.lowC 49 1 [48, 51, 53, 57, 33] (by decide)),(m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))⟩⟩,⟨(m.lowC 49 1 [48, 51, 53, 33, 17] (by decide)),⟨(m.lowC 49 1 [48, 53, 57, 33, 17] (by decide)),(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩,⟨⟨(m.upC 50 0 [51, 54, 34] (by decide)),⟨(m.upC 50 1 [51, 54, 34] (by decide)),(m.upC 50 1 [51, 58, 34] (by decide))⟩⟩,⟨⟨(m.upC 50 1 [51, 34, 18] (by decide)),(m.upC 50 1 [48, 54, 34] (by decide))⟩,⟨(m.upC 50 1 [54, 58, 34] (by decide)),(m.upC 50 1 [54, 34, 18] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLL :=
  ⟨linkRootsRLLLL m,linkRootsRLLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRL :=
  ⟨⟨⟨⟨(m.lowC 50 1 [51, 48, 54, 58, 18] (by decide)),⟨(m.sepC 51 (by decide)),(m.upC 51 0 [50, 49, 55] (by decide))⟩⟩,⟨(m.upC 51 0 [50, 49, 59] (by decide)),⟨(m.upC 51 0 [50, 55, 59] (by decide)),(m.upC 51 0 [49, 55, 59] (by decide))⟩⟩⟩,⟨⟨(m.upC 51 0 [49, 55, 35] (by decide)),⟨(m.upC 51 0 [49, 59, 35] (by decide)),(m.upC 51 0 [55, 59, 35] (by decide))⟩⟩,⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)),⟨(m.upC 51 1 [50, 49, 55] (by decide)),(m.upC 51 1 [50, 49, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)),⟨(m.upC 51 1 [49, 55, 59] (by decide)),(m.upC 51 1 [49, 55, 35] (by decide))⟩⟩,⟨(m.upC 51 1 [49, 59, 35] (by decide)),⟨(m.upC 51 1 [55, 59, 35] (by decide)),(m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩,⟨⟨(m.upC 52 0 [53, 54, 36] (by decide)),⟨(m.upC 52 0 [54, 36, 20] (by decide)),(m.upC 52 1 [53, 60, 36] (by decide))⟩⟩,⟨⟨(m.upC 52 1 [53, 36, 20] (by decide)),(m.upC 52 1 [54, 48, 36] (by decide))⟩,⟨(m.upC 52 1 [54, 36, 20] (by decide)),(m.upC 52 1 [48, 36, 20] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLRR :=
  ⟨⟨⟨⟨(m.lowC 52 1 [53, 54, 48, 60, 20] (by decide)),⟨(m.sepC 53 (by decide)),(m.upC 53 0 [52, 49, 61] (by decide))⟩⟩,⟨(m.upC 53 0 [52, 61, 21] (by decide)),⟨(m.upC 53 0 [55, 49, 61] (by decide)),(m.upC 53 0 [55, 49, 21] (by decide))⟩⟩⟩,⟨⟨(m.upC 53 0 [55, 61, 21] (by decide)),⟨(m.upC 53 0 [49, 61, 37] (by decide)),(m.upC 53 0 [49, 61, 21] (by decide))⟩⟩,⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)),(m.upC 53 1 [52, 55, 49] (by decide))⟩,⟨(m.upC 53 1 [52, 55, 21] (by decide)),(m.upC 53 1 [52, 49, 21] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 53 1 [55, 49, 37] (by decide)),⟨(m.upC 53 1 [55, 37, 21] (by decide)),(m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))⟩⟩,⟨(m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)),⟨(m.lowC 53 1 [52, 55, 61, 37, 21] (by decide)),(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩,⟨⟨(m.lowC 53 1 [55, 49, 61, 37, 21] (by decide)),⟨(m.sepC 54 (by decide)),(m.upC 54 0 [55, 52, 62] (by decide))⟩⟩,⟨⟨(m.upC 54 0 [55, 62, 22] (by decide)),(m.upC 54 0 [52, 62, 22] (by decide))⟩,⟨(m.upC 54 0 [50, 62, 22] (by decide)),(m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLLR :=
  ⟨linkRootsRLLRL m,linkRootsRLLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLL :=
  ⟨linkRootsRLLL m,linkRootsRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLL :=
  ⟨⟨⟨⟨(m.upC 54 1 [55, 52, 62] (by decide)),⟨(m.upC 54 1 [55, 52, 22] (by decide)),(m.upC 54 1 [55, 50, 62] (by decide))⟩⟩,⟨(m.upC 54 1 [55, 50, 22] (by decide)),⟨(m.upC 54 1 [55, 62, 22] (by decide)),(m.upC 54 1 [52, 50, 62] (by decide))⟩⟩⟩,⟨⟨(m.upC 54 1 [52, 62, 22] (by decide)),⟨(m.upC 54 1 [50, 62, 22] (by decide)),(m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))⟩⟩,⟨(m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)),⟨(m.sepC 55 (by decide)),(m.upC 55 0 [54, 53, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 55 0 [54, 53, 23] (by decide)),⟨(m.upC 55 0 [54, 51, 23] (by decide)),(m.upC 55 0 [53, 51, 23] (by decide))⟩⟩,⟨(m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)),⟨(m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))⟩⟩⟩,⟨⟨(m.upC 55 1 [54, 53, 39] (by decide)),⟨(m.upC 55 1 [54, 51, 39] (by decide)),(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))⟩⟩,⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)),(m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))⟩,⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)),(m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRLR :=
  ⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)),⟨(m.pinC 56 0 (by decide)),(m.pinC 56 1 (by decide))⟩⟩,⟨(m.upC 56 0 [57, 58] (by decide)),⟨(m.upC 56 0 [57, 60] (by decide)),(m.upC 56 0 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 0 [58, 60] (by decide)),⟨(m.upC 56 0 [58, 40] (by decide)),(m.upC 56 0 [58, 24] (by decide))⟩⟩,⟨(m.upC 56 0 [60, 48] (by decide)),⟨(m.upC 56 0 [60, 40] (by decide)),(m.upC 56 0 [60, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 56 0 [48, 24] (by decide)),⟨(m.upC 56 0 [40, 24] (by decide)),(m.upC 56 1 [57, 58] (by decide))⟩⟩,⟨(m.upC 56 1 [57, 48] (by decide)),⟨(m.upC 56 1 [57, 40] (by decide)),(m.upC 56 1 [57, 24] (by decide))⟩⟩⟩,⟨⟨(m.upC 56 1 [58, 60] (by decide)),⟨(m.upC 56 1 [58, 48] (by decide)),(m.upC 56 1 [58, 40] (by decide))⟩⟩,⟨⟨(m.upC 56 1 [58, 24] (by decide)),(m.upC 56 1 [60, 40] (by decide))⟩,⟨(m.upC 56 1 [60, 24] (by decide)),(m.upC 56 1 [48, 40] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRL :=
  ⟨linkRootsRLRLL m,linkRootsRLRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRL :=
  ⟨⟨⟨⟨(m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide)),⟨(m.sepC 57 (by decide)),(m.upC 57 0 [56, 59, 61] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 59, 49] (by decide)),⟨(m.upC 57 0 [56, 59, 41] (by decide)),(m.upC 57 0 [56, 59, 25] (by decide))⟩⟩⟩,⟨⟨(m.upC 57 0 [56, 61, 49] (by decide)),⟨(m.upC 57 0 [56, 61, 41] (by decide)),(m.upC 57 0 [56, 61, 25] (by decide))⟩⟩,⟨(m.upC 57 0 [56, 49, 25] (by decide)),⟨(m.upC 57 0 [56, 41, 25] (by decide)),(m.upC 57 1 [56, 59, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 57 1 [56, 59, 49] (by decide)),⟨(m.upC 57 1 [56, 59, 41] (by decide)),(m.upC 57 1 [56, 59, 25] (by decide))⟩⟩,⟨(m.upC 57 1 [56, 61, 41] (by decide)),⟨(m.upC 57 1 [56, 49, 41] (by decide)),(m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))⟩⟩⟩,⟨⟨(m.sepC 58 (by decide)),⟨(m.upC 58 0 [59, 56, 62] (by decide)),(m.upC 58 0 [59, 56, 50] (by decide))⟩⟩,⟨⟨(m.upC 58 0 [59, 56, 42] (by decide)),(m.upC 58 0 [59, 56, 26] (by decide))⟩,⟨(m.upC 58 0 [56, 62, 42] (by decide)),(m.upC 58 1 [59, 56, 62] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRLRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRLRRR :=
  ⟨⟨⟨⟨(m.upC 58 1 [59, 56, 50] (by decide)),⟨(m.upC 58 1 [59, 56, 42] (by decide)),(m.upC 58 1 [59, 56, 26] (by decide))⟩⟩,⟨(m.upC 58 1 [56, 62, 50] (by decide)),⟨(m.upC 58 1 [56, 62, 42] (by decide)),(m.upC 58 1 [56, 62, 26] (by decide))⟩⟩⟩,⟨⟨(m.upC 58 1 [56, 50, 26] (by decide)),⟨(m.upC 58 1 [56, 42, 26] (by decide)),(m.sepC 59 (by decide))⟩⟩,⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩,⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)),(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.upC 59 1 [58, 43, 27] (by decide)),⟨(m.upC 59 1 [57, 51, 43] (by decide)),(m.upC 59 1 [57, 43, 27] (by decide))⟩⟩,⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)),⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)),(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩,⟨⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)),⟨(m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)),(m.sepC 60 (by decide))⟩⟩,⟨⟨(m.upC 60 0 [61, 62, 56] (by decide)),(m.upC 60 0 [61, 56, 52] (by decide))⟩,⟨(m.upC 60 0 [61, 56, 44] (by decide)),(m.upC 60 1 [61, 56, 28] (by decide))⟩⟩⟩⟩⟩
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
  ⟨⟨⟨⟨(m.upC 60 1 [62, 56, 44] (by decide)),⟨(m.upC 60 1 [62, 56, 28] (by decide)),(m.upC 60 1 [56, 52, 28] (by decide))⟩⟩,⟨(m.upC 60 1 [56, 44, 28] (by decide)),⟨(m.sepC 61 (by decide)),(m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))⟩⟩⟩,⟨⟨(m.lowC 61 0 [60, 63, 57, 45, 29] (by decide)),⟨(m.lowC 61 0 [60, 63, 53, 45, 29] (by decide)),(m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))⟩⟩,⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)),⟨(m.lowC 62 0 [63, 60, 58, 54, 46] (by decide)),(m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.lowC 62 0 [63, 60, 58, 46, 30] (by decide)),⟨(m.lowC 62 0 [63, 60, 54, 46, 30] (by decide)),(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩,⟨(m.lowC 62 1 [63, 60, 58, 54, 46] (by decide)),⟨(m.lowC 62 1 [63, 60, 58, 54, 30] (by decide)),(m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))⟩⟩⟩,⟨⟨(m.lowC 62 1 [63, 60, 54, 46, 30] (by decide)),⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)),(m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))⟩⟩,⟨⟨(m.upC 63 0 [62, 61, 59] (by decide)),(m.upC 63 0 [62, 61, 55] (by decide))⟩,⟨(m.upC 63 0 [62, 61, 31] (by decide)),(m.upC 63 0 [62, 59, 55] (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLLR :=
  ⟨⟨⟨⟨(m.upC 63 0 [62, 59, 47] (by decide)),⟨(m.upC 63 0 [62, 59, 31] (by decide)),(m.upC 63 0 [62, 55, 31] (by decide))⟩⟩,⟨(m.upC 63 0 [62, 47, 31] (by decide)),⟨(m.upC 63 0 [61, 59, 47] (by decide)),(m.upC 63 0 [61, 59, 31] (by decide))⟩⟩⟩,⟨⟨(m.upC 63 0 [61, 55, 31] (by decide)),⟨(m.upC 63 0 [59, 55, 31] (by decide)),(m.bitC 0 0 (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.bitC 0 1 (by decide)),(m.bitC 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.conC 2 (by decide)),⟨(m.bitC 0 3 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 0 5 (by decide)),⟨(m.conC 5 (by decide)),(m.conC 7 (by decide))⟩⟩⟩,⟨⟨(m.conC 8 (by decide)),⟨(m.conC 9 (by decide)),(m.conC 10 (by decide))⟩⟩,⟨⟨(m.conC 11 (by decide)),(m.bitC 5 0 (by decide))⟩,⟨(m.bitC 5 2 (by decide)),(m.bitC 6 2 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLL :=
  ⟨linkRootsRRLLL m,linkRootsRRLLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRL :=
  ⟨⟨⟨⟨(m.bitC 10 3 (by decide)),⟨(m.bitC 11 5 (by decide)),(m.bitC 14 0 (by decide))⟩⟩,⟨(m.bitC 18 4 (by decide)),⟨(m.bitC 18 5 (by decide)),(m.bitC 20 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 21 1 (by decide)),⟨(m.bitC 21 2 (by decide)),(m.bitC 21 3 (by decide))⟩⟩,⟨(m.bitC 22 1 (by decide)),⟨(m.bitC 22 3 (by decide)),(m.bitC 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 25 2 (by decide)),⟨(m.bitC 25 3 (by decide)),(m.bitC 25 4 (by decide))⟩⟩,⟨(m.bitC 25 5 (by decide)),⟨(m.bitC 30 4 (by decide)),(m.conC 5 (by decide))⟩⟩⟩,⟨⟨(m.bitC 31 0 (by decide)),⟨(m.bitC 31 1 (by decide)),(m.bitC 31 2 (by decide))⟩⟩,⟨⟨(m.bitC 31 5 (by decide)),(m.conC 11 (by decide))⟩,⟨(m.bitC 33 0 (by decide)),(m.bitC 33 5 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLRR :=
  ⟨⟨⟨⟨(m.bitC 34 0 (by decide)),⟨(m.bitC 34 1 (by decide)),(m.bitC 34 2 (by decide))⟩⟩,⟨(m.bitC 34 4 (by decide)),⟨(m.bitC 34 5 (by decide)),(m.bitC 36 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 36 1 (by decide)),⟨(m.bitC 36 2 (by decide)),(m.bitC 36 3 (by decide))⟩⟩,⟨⟨(m.bitC 36 4 (by decide)),(m.bitC 36 5 (by decide))⟩,⟨(m.bitC 39 0 (by decide)),(m.bitC 39 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 41 1 (by decide)),⟨(m.bitC 41 2 (by decide)),(m.bitC 41 4 (by decide))⟩⟩,⟨(m.bitC 43 0 (by decide)),⟨(m.bitC 45 0 (by decide)),(m.bitC 46 1 (by decide))⟩⟩⟩,⟨⟨(m.bitC 46 2 (by decide)),⟨(m.bitC 46 3 (by decide)),(m.conC 4 (by decide))⟩⟩,⟨⟨(m.bitC 49 1 (by decide)),(m.bitC 49 2 (by decide))⟩,⟨(m.bitC 49 3 (by decide)),(m.bitC 51 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRLR :=
  ⟨linkRootsRRLRL m,linkRootsRRLRR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRL :=
  ⟨linkRootsRRLL m,linkRootsRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLL :=
  ⟨⟨⟨⟨(m.bitC 51 4 (by decide)),⟨(m.bitC 54 2 (by decide)),(m.conC 3 (by decide))⟩⟩,⟨(m.bitC 54 4 (by decide)),⟨(m.bitC 55 1 (by decide)),(m.bitC 55 2 (by decide))⟩⟩⟩,⟨⟨(m.bitC 55 3 (by decide)),⟨(m.conC 9 (by decide)),(m.bitC 55 5 (by decide))⟩⟩,⟨(m.conC 2 (by decide)),⟨(m.bitC 59 0 (by decide)),(m.bitC 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.bitC 59 2 (by decide)),⟨(m.conC 8 (by decide)),(m.bitC 59 5 (by decide))⟩⟩,⟨(m.conC 0 (by decide)),⟨(m.conC 1 (by decide)),(m.bitC 61 0 (by decide))⟩⟩⟩,⟨⟨(m.bitC 61 1 (by decide)),⟨(m.conC 7 (by decide)),(m.bitC 61 2 (by decide))⟩⟩,⟨⟨(m.bitC 61 3 (by decide)),(m.bitC 61 5 (by decide))⟩,⟨(m.bitC 62 0 (by decide)),(m.conC 6 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRLR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRLR :=
  ⟨⟨⟨⟨(m.bitC 62 1 (by decide)),⟨(m.unitC 32 0 (by decide)),(m.unitC 32 1 (by decide))⟩⟩,⟨(m.pairC 2 0 4 0 (by decide)),⟨(m.pairC 2 1 11 0 (by decide)),(m.pairC 2 0 19 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 2 1 19 0 (by decide)),⟨(m.pairC 2 0 55 0 (by decide)),(m.pairC 2 1 55 0 (by decide))⟩⟩,⟨(m.pairC 2 0 59 0 (by decide)),⟨(m.pairC 2 0 61 0 (by decide)),(m.pairC 4 1 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 4 1 14 0 (by decide)),⟨(m.pairC 4 0 19 0 (by decide)),(m.pairC 4 1 19 0 (by decide))⟩⟩,⟨(m.pairC 4 1 22 0 (by decide)),⟨(m.pairC 4 0 55 0 (by decide)),(m.pairC 4 0 59 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 4 0 61 0 (by decide)),⟨(m.pairC 7 0 11 0 (by decide)),(m.pairC 7 0 19 0 (by decide))⟩⟩,⟨⟨(m.pairC 7 0 25 0 (by decide)),(m.pairC 7 0 49 0 (by decide))⟩,⟨(m.pairC 11 0 19 0 (by decide)),(m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRL :=
  ⟨linkRootsRRRLL m,linkRootsRRRLR m⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRL {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRL :=
  ⟨⟨⟨⟨(m.pairC 11 0 25 0 (by decide)),⟨(m.pairC 11 0 31 0 (by decide)),(m.pairC 11 0 49 0 (by decide))⟩⟩,⟨(m.pairC 11 0 55 0 (by decide)),⟨(m.pairC 11 0 59 0 (by decide)),(m.pairC 11 0 62 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 14 0 19 0 (by decide)),⟨(m.pairC 14 0 22 0 (by decide)),(m.pairC 14 0 25 0 (by decide))⟩⟩,⟨(m.pairC 14 0 31 0 (by decide)),⟨(m.pairC 14 0 59 0 (by decide)),(m.pairC 14 0 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 14 0 62 0 (by decide)),⟨(m.pairC 19 0 22 0 (by decide)),(m.pairC 19 0 25 0 (by decide))⟩⟩,⟨(m.pairC 19 0 31 0 (by decide)),⟨(m.pairC 19 0 38 0 (by decide)),(m.pairC 19 0 38 1 (by decide))⟩⟩⟩,⟨⟨(m.pairC 19 0 41 0 (by decide)),⟨(m.pairC 19 0 49 0 (by decide)),(m.pairC 19 0 55 0 (by decide))⟩⟩,⟨⟨(m.pairC 19 0 59 0 (by decide)),(m.pairC 19 0 61 0 (by decide))⟩,⟨(m.pairC 19 0 62 0 (by decide)),(m.pairC 22 0 25 0 (by decide))⟩⟩⟩⟩⟩
set_option maxHeartbeats 8000000 in
theorem linkRootsRRRRR {f : Assignment} (m : Model f) : Replay.Claims f trieRRRRR :=
  ⟨⟨⟨⟨(m.pairC 22 0 31 0 (by decide)),⟨(m.pairC 22 0 49 0 (by decide)),(m.pairC 22 0 62 0 (by decide))⟩⟩,⟨(m.pairC 25 0 31 0 (by decide)),⟨(m.pairC 25 0 38 0 (by decide)),(m.pairC 25 0 41 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 25 0 49 0 (by decide)),⟨(m.pairC 25 0 55 0 (by decide)),(m.pairC 25 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 25 0 61 0 (by decide)),(m.pairC 25 0 62 0 (by decide))⟩,⟨(m.pairC 31 0 55 0 (by decide)),(m.pairC 31 0 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨(m.pairC 31 0 61 0 (by decide)),⟨(m.pairC 31 0 62 0 (by decide)),(m.pairC 38 0 55 0 (by decide))⟩⟩,⟨(m.pairC 38 1 55 0 (by decide)),⟨(m.pairC 38 0 59 0 (by decide)),(m.pairC 38 0 61 0 (by decide))⟩⟩⟩,⟨⟨(m.pairC 41 0 49 0 (by decide)),⟨(m.pairC 49 0 61 0 (by decide)),(m.pairC 55 0 59 0 (by decide))⟩⟩,⟨⟨(m.pairC 55 0 61 0 (by decide)),(m.pairC 59 0 61 0 (by decide))⟩,⟨(m.pairC 59 0 62 0 (by decide)),(m.pairC 61 0 62 0 (by decide))⟩⟩⟩⟩⟩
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
def a0 : List Nat := [1879216128,5100507137,9395474434,36243148803,37316890628,43759341573,39464439814,43759407111,39464570888,43759538185,43759800330,46182978195468,151736094461965,81369497767950,151738241945615,151742536912912,327691245096977,433244361363474,433245435105299,362878838411284,433247582588949,433251877556246,340889143185433,464034445496346,393666775060507,94568470122525,367281180872734,376077810765856,499223113076769,499224186818594,23356280867,19596021796,27651706917,23354118182,27649085479,57720213545,62015180842,62015639595,57718050860,62013018157,195732667797551,230917039886384,160547220000817,230919187501106,459649822396468,477242008440885,512426380529718,442056560644151,477244156055608,512428528144441,459649820430394,512430675628091,477242006474812,512426378563645,28725121086,398961164933269543421546560,63089053761,55033827394,63086891075,34536232497912903700549,178141555494982,204529834561607,239718501879880,459650896138313,521224621297738,486039175204939,521223547293772,450852653797453,521227842523214,521223545458767,21745864785,25503961171,29798928469,21206896727,32174977212080062009432,208931102888025,490440443531354,477245765029979,490439906529372,472846644777053,490439904563294,543216462696543,208932176760928,490441517404257,490440980271202,490440978436195,481642737930340,34536448719079703908453,244119770468454,543221297156200,512434432610409,525628572143724,244120844341357,244120305373294,552018464051311,521231599505520,525629647851633,525629646016626,516831405510771,31947657332,33021399157,33021464695,31946543224,31945494649,33020809338,33020285051,33019236476,26576785533,22281818238,66311590015,65774129280,65773604993,65772556418,67385397379,66311000196,66310475909,67384217735,67383169160,60941766793,302267762492004626020765834,274910391472267,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657325208,538822176313497,279308438048922,266113761120411,266113760596124,266113759547549,279307900129438,560817778692255,547623101763744,547623101239457,547623100190882,560817241297059,560817240772772,560817239724197,543220758712486,543216463745191,279309511921832,274910928015529,274910927491242,556420267085995,560818314645676,560818313597101,552017925607598,552013630640303,4107749085576597681,290175846595386507745562803,35421892403824187412662,295012731564574974149791928,23909610725211147210939,4026765501,6174249150,10469216447,36780085441,38390698179,40538181829,44833149127,3490025673,4026896587,11543089357,37853958351,38390829265,41612054739,45907022037,120960507810006,116561923903703,116561923379416,402469848453337,411266478346458,402469311058139,402469310533852,411265403556061,391704363136410020340699358,391706724319651455163306207,31289353326164871090400,33650536567599693697249,394124871286943072905269474,33945864629959086248163,200133935993060,472847183614181,481643276636390,468448598135015,472846644646120,481642737668329,508035851194602,516831944216811,503637265715436,25962752079892577304348280902127854,2079965361398734984301899256049,111947714802,110876397813,114094936310,494455678061052546466844920,2476152119350389026210031046906,113021456635,116243075325,301056917940763964056211711,291385511383846930658562305,20771653705709708026163038458679556,228513546299462681098326278,295010370147117758516138248,102823137547,102286266637,113023684878,28042366043830084112657,102284431634,3773395991840173693419877044499,696981374102783336584288512231770890440980,478750269027835068952154390,484784271504135513069195544,308304126367774272855937307,2198811231504886504404969623836,113022505245,2535609513438380717716632736030,37783417958417406103840,3783299521305122794240196153633,170161387127468202615645079795671437610,470287788290532664729211180,8600633083084023788327799076557103,470277161668759962972721456,67797605706495997883648211980384342324,309522645683378482124132661,2416744297419774144189433155894,309521760077484981921517880,461828407236833154376339771,309522645521242297663721795,10304702164991478401066422056653124,111948763461,301056475002715806500065608,309522645683343297752043849,10304702166201142054406405964435789,20771653702081897369456455469699412,37783526058004213338454,111950074201,102284038492,37634727005355653271901,114095001950,3723878399419406515654096589151,1881880445346907620353327534432,299841498110505284307390817,2079960525695456527984223687010,302259054529800367040696675,2535609513438380752900200042853,34536232493505190302055,3773381483992360453135567819114,309522645665335495506235758,2436495720376259463441191571823,36749283289814641971571,309522645611292299977789813,309521760131528172617109879,696981374102783336584288512231770889916793,3763492480381408740881655828858,302266581756288516842918267,2476152119350389026202514788733,29856974740725743986936139547644286,30830530399284500837764638853992831,4159629665732441675994727584128,3179170265135377921183987667329,308312391481982579375968642,4120019211105230444888229417347,24989077542822864908519858592584068,3773395991840173693417729036677,70456386216624323759461067773664432521,309521760131547963826409866,372358007887384040822149516,43204940494870398008804077117526118798,3050356800613450082208637424018,3783298311641415349487571767699,1938453072505124126963317885601132298506645,479948568225676996370370967,479958604479581744309408155,70457359891139638563532955323616924062,696975387951878086046353748768250269405599,116242682272,3773381483992360453135567294881,1938453072505124126963317885607733932200354,696982703574227489305465605738508566008227,30830530399284500837764636974944677,308312981777792938081489318,3783299521304960605267365433768,114097164713,3723878398533908688737902825902,3763492480676610742045980365231,2436495720376259463445486866864,115169989041,3060318349957280364977865232818,25962752021863695313052498836361651,696982703330828645146361929322973008728504,2292419178002394448254877134422637060821438,213351479155282403686396023352931914176,111947452865,36749337333016075899332,2079965361398698948907810525637,2476177510334501825987165655494,86177190344,4169536812676645655884194386378,2436488466673677744486849548747,372366714822651027402133964,116241764813,67797605706496000835523644320311874001,163514598081719703039442570109407990228,34831632655246777520598,111949287895,2297893588806078745407587095000,696981374102783355927101626065837685215706,83086648750900355681845256572353122780,287123632921345234632269049637967237599,30830530401702795198825277953577440,489630011036498777707057634,84415795448678549124482310457865507300,3723878399124258614864468775399,32470161148251430588905,454574999821002989960434156,37192743583977506771438,30992789678531565930450872033055215,696981374102783361978372380764608531010033,114096771570,2436495720376259463439580762612,302267467254038449236808182,20284846164662158320711406885868025,696982703574217576106217593362919740903932,696982703574168056086794538922665426522622,272041074722333990310547967]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 179594970624833121092178848283751819183860183214633293460590246380934179027293070630286614907125519627571309639470748311001947838116343534812429728610638936889112290624026848633610928295523173973197717482706213948175283834274540995369017941099483085927372029591165746636543748762187773127057162688803644086074051695505854605610159892666009359462001711431151075910491875523722021476608447714039304054729304552052021059719763876302387272260802304888969469279841407101613766783782993337729455703718184156287525422322089389030195589110498835891625225366482260463951828134686540747127185144201645666791309038809527012718998086568897050296476536981405771194102881943091432588966241181995391309367490559311347593363750189512890620523869329435774049745005147893849081622479821616240728216987463295896079653904483656960814022452099208678994654915457051252710505070165627916406858099639250646056749579663505727532433405000239509800076819790785949020101398435267576637450746890163121922113697324080728698919270513512516404406199720911737280919849958378880306457235002019703056500577539909246523893818360819315883539535837236580402517038304052407905505524155353325545735439509615096903630150956652116428516374437306819776868651341174945700483221348423174494446763509372440278820012771286542713964167115922692241869530248775315806467319658441118917600624364101025971133668196717044098674694474250996641929195036367637581626996308662152144323808865308461917745042081270512288674408636668786307166196206213616133778756917159253272500920864158456269126824249367954635460285856935479044432057895673823708136477574325600416789925985302488487883378949963317982049748143127338120851143026848340188347076199264389734837087183441304515160522361267774916975830955494830928015727759543309676581863835266890207743883626217888491737891492315966619003999887462981622772382938941494518787987694171039102805213890798651954527171563179903043272514712276831410367384614985742820924306073200947328231501478811131344937072099257118057957505847798718487130381076664756194456641514733048592605150560359915141419449300262175339733442217579096341255906297203217906275677118478300958799264713915220913312393022501285510797662384281115369603969560638402455995842805245389990879960473901480925665259861220848966674199638884218477241039401430775640047472179383555526877525103931646953498574820342712625883419510539237474742726859696854671443277844484181659185783252352333389623534227519430190026401051548765995957874646264815588077593046114126739106765318922299659019992370380810056889239128588897921582341098845800251655989538839882163675511373924696256708848330186472883425882286737550575683964377001324219994993298348689808118952127701066440673531680363556077679855295941897882043227434612700221860557088071521498504055060643458757110499080983563237500840406164760428103403019680829677790153392775487260505295959473705853991908120345602173335343606766681288073047304914993930340168353788165123848889316234505195331733983950260684053191860122153837494001174137716842927503815664431065012085032353946251524221886328276752312164125349484062831185756252093657610380780821163246494356355783969335049366463550548851011426040124608137630934861050983141316261232927030628000902597548259712471509567712168947322013228171056841760447273512304594406142553769104074037818434036287414794813905957353719473717958054177259216832390970190563108120586007892151996769807846118282719506911224290498485657737245337890066795980302153330366778771556976947756190926532229335479349901854629612671677782257467754264992007927728261347373166782856230083061343624631408590277743420930241420140477492429561699761085721574468938489938094621195920945731295936329468817028346189766967529346079647368256529472413814346980374934437796511476690022486406979860260460678045975008671871415286319340557318685120463405983448604670411791297991017887728798466233152077295570109065122061826846868921687237507431119921448098491021711969361224058231229221961239727972270460972965823513367801347989304101268283542474774300040696845400249189521158672588643142065673426640441358936211134917577092489103417265821069601809471995843861816336200422533830885778871388965294805073696181769750928995870676477439011106578873245689343042189161370277273927351966333505829339138)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32321614270791040504321,25962752079892577412450068075024898,3763492480676610709047746138627,32026394321216353145349,470287197922664710911758855,459410703171527897864081929,295012731564574974148907531,5709671416650001142840272022768066078206071308,2466254643221563339705142219277,2515763782460643896209788113423,2515784337298990773601278628368,2377133843235266624495679705617,278084522940468074709783058,2387030109256473972392024347155,2466258271770738309985568297492,170161387157173928150219454293667484181,1393962083348219515827363953236592911716886,170161387127454899856350316260863775255,2466254643222374020623417741849,2228553225847157128276899795482,33945143970446965805595,34535439789602838221340,31583672463447323906589,29517817253581004345886,360275538129070279925764639,442483380261475680100225568,336094070185633119124132385,324003335781555780356018722,355439244482730615270085155,423138205676134613663027748,272040779628476411782599205,253902021312832249476518438,406213243949297436000260647,297422908529495076428681769,1257898213499540007081870234154,1257898213499503969488221245995,3763492480381408787059264885292,3783298311641415378067088445997,35049271596843900279592537636475438,493256788495342665231176239,493257378863210619048628784,113023029809,475123491568991181428036147,282920816586794549789332024,282920816586794547641848377,282920816586794543883751994,282920816586794551936815675,282920816586794546031235644,282920816586794546568106557,282920816586801150348759614,2317687329479020958471240487487,2317687329479129066854140875328,2317687329479020945277100757569,30255578934535570723394,34682797512225863111235,4863953572553265734,25680894517037350785609,25680894486251025207884,4169536812676645655879899419213,4169536812676645587701587546702,24795342688717003559508,166173459780896683451945461498086232661,3819512132756705879,2387034944959824488510545728094,26043881732822558899625518589284959,308312981777792936201654880,302267467019816075650634338,308312391481982578569744995,3723878398533314149815147074149,2466254644403037698934866973289,696981374102783355927101626065837685740139,277154422952952319775224271699651990127,250569863037254002317148130494045098608,279811905220486822755186768686405522035,31583672470044662272630,10705599157034764189000075640552232148236767868,2476148492572930182322506863229,2387020430027524740010880668286,279289906678997778231399040,2079965362136568718453262357121,34535493832798366831234,36306615475246240862852,275659880251032605258060421,95841587846,37783526057994817868424,317309547632615659758158690172641915485339541842367117,3050424501049698372588841570959,2268127411667122595333709861520,2228552013379490587304383484564,309522645611320897482625764,380168002392596665094567311982422365111180523290694379,6277856097505084495508053932784691077381883256430996198181,5709671415985143864994263313957217326492717862,4107742508908417833,18662045389796671148174191923303210,295011108088942715088802603,2228552016921805903403476980525,2069121502376488532262019579972065099387697,32911838036754411623218,2228552016921805888008971621172,85080409585200949090504828480282989373,5709682307679990442941291343284903423822795598,1350403942564537833399225782042702287704911,1747775317402372344328459111946112991105878,5709682307680071592390374684877676746204812120,604413934853521054189001693485418028405605,593522905270057345984512122461195089154923,164178806342230369147496859491783414703,1361255759516408360197053730528824851633078,144902403650779691568502618205111718839,1350403944430539332438731522341208832807895,36455018197933184127961,170161630486659582732609424935191778270,1043087759789181155609954285874702418218858161470658544526115953970604639192860237595658884095]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 507069618101805847013586487340348729530861371483900272572407090074929925653571320528678777822320414381855227704036649773830312246259165897622702022648891227487950003391800673628409952884473741155368517914506142251934036254401532758947907443306294745653532257484514914768237947552170355427412077653048098967421027963499747196747984294879406626267134732441830357601442803524925667057620280557058382473004857536188293993709814171265091732653107103512928675588225214198817166879880808261421241512780337808954120934263408873953797208688935876446811417416470907477720380682204158669505171161471089519203271375879313100490139682919862763768192196567568832332553834180342290355442153457224623983827987854651906692822343992664867636429961256675988257407683116050206187857210786672941958080736438832593367439572115122623655344707541140112807924305664457673997154834930322131875988329401172456550622092116761064091433537614856952565407291255384541984484382758104313200878168569110602033030978922201495154331804544244539195612346376698096695474876475672194242095959706994174215599568355734082133530096336324182228759882073417105030709060597849365819537327876029687850958112881396870202916068398650473540237072057013819520875353322258848662631740680638735655464279287336160387188072903344480742162827400538164614191870478751264361462136054801204733504050745453320894788279846654764248393338043731081363802141663301528743378422660962916837869984091692764779712690282583838860964935629717879537007080480316292185913673750475078856088825098148323008738817898831061325796023037436991566107140256653906383319328287242981799784483252942771391277226702491477398415142189208856330653402972753932090488247625818185778578654490282559243851580779172003449549418694415570806446884583501403052675925917208492134633562590392747616489759810865784250553281191511925843933498787924292769075446745984490487212514441139914719136388052774330811935207859733867613373045696214000676951819792407714612009376105088658417248959187825873603019175651413084673900283283382322657900229687540368693872929119286729079551109693911326818931680778352689507671756688938705277571471088926267304135107539646153936135435708770589810477424898079087910714730017694229645854658649250742386840079254471563624274854469725038146908099244778623552641951288968470298067958020124276096922344964586939396736780753772978949955225144498523179218249630693826240432418844270861946319835637137374455414198766909066175656147088878708878404766096184629563667482641898562680165661237726897038151342501036877129376790879450086377262398831870792692962818514534277646256187947642444579885758085262190229872583176352991500372503851160399531830570472057669269641161372278145679522301948495930482271397303581811038205239389757503738356644624887488781744034758848852534237196324578544973646558230166481205293092719727932117008364832764041962683499036899484527908844786878980325740321344111853952595049220189027921328628058762051022140910860906573400026724342151511057367552824639672353023402844212768871307745184021820486440989266154900885547025774633944120014359670164987782496358434751645606051402303175755653453429403473588160310878652683966882505075790604390004159161307310806613100352526453897975538562896434747268249556840282816317591463830889538025975012333713777379631648209996875290)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [298634195532335740548813858,277154422952952319775224271699652514981,696982703574217583366856150860193460917418,25962752021863400093072131648689344,302259054529800367040795843,2535592586705766480249178592460,2476109802076023400422259463468,2476109802076023376232463045933,3451287888355651213046970999183357187213984981948305607125586215703854,2228552017806835285577062618415,27156489905753658496306,680641837260320210849177688211651086849333,290166990302589734903616822,2476152119645536931389383808311,33208084954392925541691,2535573240645593264475337495869,85080734113695610434880810926968804672,10259567930148826023601895396076186027450176835,85080734113695610434880810926969328966,259947093583189105867265352,2436561009897618968197820126538,276876482852898333780481355,461828554846816746537981261,1393965405119936693077053500644861850948944,29856974740725743986936139279144273,2535602256193645803445099730259,691536856231969060364920366684918390986070,4143813095423579482,3763492480676610735434146157915,3050356800613450082206221505884,3050424501049698372593137063262,3050424501049698372587767829857,18243686561005654557808087485114705637470836070,696981372966780223431342817348940668376426,3423140386208716140,309521759915285021760066926,2278081712621087464774601807215,2466267943767591037377671599473,34241282748907394602355,2535609513438380730910772794740,35273309543754053522805,3763492480676610709049088316790,3723877189608053051911195858296,696975391846130435672271264922239427548538,2227012519653604516969650643044061765899643,299849025120701881922098556,85080896432393560500852723380489983357,3763491271455481086042254513536,37634781048553328579969,1663987281658921707677504771459,44214974365898902536844484252674918008472383722885,2387032521352242679496432883079,2416735833167915194939288622472,2535609513438380717724418381193,93547479525076172403208081895146747496822882964877,2476167837747515529981718926734,3050387024349290319090063021455,2535609513438380717715827430800,2535609512847994848568916415889,6277865081356719887488644578756705666195658662546679010717,203121970107112593835693470,37635789863667294770594,36306507388855183971748,1393962083753946968700809828744530660431271,2476167837747515523384649160104,309521760131563365848552873,2436557382677474330519436203434,297423794045288006176937387,2476149696628070683185024570797,25962742176372263129407868882032047,2476164203737996141722784830896,2003805897119490486601946643012169627080115,272040631477986096472167863,25680714304861597832633,302267762492004611255801274,2228552016921805903403476587964,74445774203715786664649797383481398718,291385954159734693022897599,3723878398533872664338930374081,247858867972308196580267459,696978715159736605054662801764389818602952,307104349142302925967627721,2525695103493445145635467236810,1355847134777367443422545482879348780570059,13630789516704225927292148277974477,27894846077250054002127,1388518230496991906639430156033233550906833,309522645232906367321216467,2377133843234203761789212300757,2317695794468569520117130728919,696981374021623979145520266242244528084445,36601078573765005841887,308312391481989175639512544,124241020251881724878482384709882280823702773994980,3723878398533818590357076350438,3723878398533872664346716018152,20122507636692574735778830236784108,20284826335851861729320266833139181,307606752617221310284414087602800184460364719731185892225805905131643737413119]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 9410261818784373751153170482698888087215980225741146397371396542018945882260242167273006275867203083041517210337123888532066224774941829615405386643141400216552011530827956135777651248229909985282445078270629661305438903644339608097619914095720095631660495283443275774695285327547100379789862049459011301494375875195554274632058326322619422306788547321550979173623418606031750971833940768085720241653820378917868924220890935196627938882632037932771014004273565454747441422333372736540154570133478060622279696215810770749615130997303373272225844796619543062540135565734589399231896139002374600248642775916792547288079945103806789806950147266552949171436337337077762941965388056585282724825226597312314859838515437590912042162193663108069572093671236014456316136879888562978369033602629529593849738985091335181863239470538107884653181328678246069883477494982158292073817012706673516473354687242849727735565897370988919884917390042115060546150799957970572988697353552718446672818732328631146990664342463019380948930598521757492262145613571929936523409818711193561208558271133434186659587806464360213208942121665014848316424799641137193448002561150273645433095589909352172479615398880197999301491838503935605032952322850882161634257276029034696060053005699226606503946480084153228810897245866564418254459197421408733765880881132610646602068567221168943876160251377490750616906600178366723896708511246273165418892999341751081824867171007743083172860622802937840994798689147697636970238502674980996685664020004120257284903924852593172759573140922050384933949265173994679216661921396265798975473524810303552248808269603616131941984567489215936524666324915763479580882252614090007832520429349963481086350576558302317963842534597216042083826974807386749849965878908755612504673340397943956468360973979985355755425481845204631342202492044144277502767590170058715357981436059398436034695453067730762439146520825249386147728903064318535654523382762682782607259954065603277880376240031358745858414038049301885107737902849400873317591031207285157939098250574365925387169182987234584324130857099408176015521630511928247805915390408897243288908657702904258206839561406829121369221704824172610756193646074802678361537390080052634445915902311385545327929506083719693018969482726106548620495703230423784344159397979308001789573347912115259454624553522730989899094132184691311401267027598583906235190031851981438296698039029135543076125595291720091125028308776529834025179531488796642286434384774436870989397990372214927968394554656330660765805688519908044260847023930689573380459340601361077684933957161310717900944394719030265313257382805083011912250194834556514743866780293073225393261639511425418477745976735772227362031364301822571945049819643500280153375090942526679341059396892803769607094263484860722026412294691219533687122327657876051527144943939930477921165881218584730257574340237575841833116536219011306725764844932910363049179736451069166752338545188471729978746178170876392877948182960520334938604363537940520279306140343087111964855838213546557370441590863854659259127240344600876179706454628753877492449528295623643320155274739127190137684166269115912888025318671342753983530557904691861209914221802241344204429230916332180274302100)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [414716969409772357265383170040585774430167425560912747055933068869,36602663981589582616136,1350399953906351003008143738521060515812978,9342475986680641550608521357253290651325848339574100792991,37487243005998113789601,27585225980556892053241351174395554,37192960029470452225700,30698553024673011177127,3050406367162404153155515979432,2297888753102746234897924626101,694496088335552018947149840121596460107617920500373178,20690375447992825597617590411826878,290177469963011560450561733,20771415987368700310882710159464142,33945143977044304172757,20690424963175954915652788619515610,11419370053230332012221845260499874674057156455,11419370043258444765767294045381167920694171587,37488324131611509561291,232138551969911445382240205,4594082886394812366,3927605124642084815,281713661888798176281106385,37783417958408547637202,19960278086147424687330798748309459,276871021877967608932833236,459410555597586292834473941,272041074776381591135360982,372357417537512892522469335,309522645611327484350404568,309522645521233511772428249,459410555597559907776632794,308312390563164690628417499,302264662988605082016061404,454574999820965605759784925,411053227052551430178740192,170161387157184804202645116086062946273,165508034338067274143306388834926991330,11419293825992863739413605161328869158417602531,33832327020622881016240913838643172,10385792185693475230774514389129189,421299791059039454717647827048748683047048630770034592035693139942,10385831800987052239343518724790247,83086161774936595842370646887915395048,84416120006802767036113277992681084906,2228535090779325331316591237100,2387032521352242677289356564461,2535602256193645803446979041262,308312981777799533271422963,1274166735317814692673022323490898125789176,272040189134397693611644921,1677063049808832362911214730312141564549114,2535592584787124932802786138107,10304702164991035156725125017769980,1225140818581441507153292157727643487967229,2476177510334213606610425714687]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 44076852298486049748381895927088545482880510734197954114174122119892819778516741442704005882711832409602711394033282195698644869892281732568471305609353157070513759194637316987439675809077922366799941210846581912948919599281180216688610490338896115854669419558010698666677814962439843224818585579385121313940263113008268054285104912113832166666057165423249573031732555754639668149300647083239012321146758408553064444445215515536156206556248084326426681887734060263411871919298978957846209327555760905024713683122028650634209383408284198779502644785843354937852116500322141043456856845865825393872797093708144875894079687396920983412938840562249276535774990850947951213654864822092174978993698246943803111891587793738148222161827450757405285467883535322882839691789157455562935052271421860310262064372536801605011765748149510281185711832593098911716701928164862589266127667113941299617275453607771151576889285244369964840363665487479420514753910087507383038966192052020735053114267028081506419559171093664240949661490174575807361127757984270763949388626975750977430578823454344800041994872475947387429299456704463354535983824267881069758666978105321088423275519767745103256374586125661518595355549565161494724384528760599969516186717871408990747966805624279771289644107984270624398268724811381741903407278365579360713780045693470091705282247639237517503563208941436044847466633742473157753551672649989089725555458801658583730626399867074994727919161310078316409747877036712401030806151850299014613280138580727254088926083621830477634907471970126756172153743012003474477492349035655481697924637611462604201403463468132251691569585299627779792903746710277434309654270655347301491224420452097013180722974737978536302267986326003812097327822466256975632523519959071793831402796886789780060997956299037553220532002331655243318109291974959199876437830446245877647266455631266504190693317675870102967613104255037028729761969030728057498639902406526048387080782093261469126883865603473919683913727855732783999088605933895209104160519406526598205489247017901793583757652608148660673290715278646049348226570401216461414842506200574384115371606180685096531780362924131265114491188448265502295996492377559175840476348931174102259633362759025045179594906116582578218617939064638200878245065670610407163485186393222949548713320704321881952129750412319605677617578434157037408208283305501112731645262429734022443091727016467734862114878586540490925570537797781599670650693563329415865221392385843573931457982539168506992440129881594268751420434302023458727481797471368363727070380069022114782266821059866635773869763814344904538877029659233896359185808040529342930092658903032416926496719254502032472718506118367484822528542908659252004125132332267220357774142322828541281668346389766865850015166786176019654931869893061312261475901767968171592409822134624903942486529368655231009943281638563141299940538525081893886178233245954111450128250877945183259910176772525186109386332841829571229010744105682038565637213421903425879481009713)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [31288920899224704030725,309522645611292308568741898,3763492480381246611295070230539,28337441763843861026829,17201464286141474253042658635290639,37634727007558166059024,25962752096817538851017276697384977,253902021745186611139287063,22433835009961551173657,37487243104964090763296,2416750342639168027689717209122,291385954105731089848113188,2535609513438380717723344640037,225993748123297664182642430146966755375,279811905220486822755186775288039217201,696982703574088823093889658419789171922996,309521760167611957567559734,2387020430027470696815352223803,309521759915375181712627773,1274162084155862289734718131013654040811587,295010370147117773816502343,914746799889189085788320324952079732971599,4040839403409636916887861598288,3921997159638240410497545672785,4050742913983030149891693353043,3931900670211633643501377427540,4119665323395141866926994967670210981923143610673255356501,502896506573474346670940203944431533044548187401164887,18243686595566799392792119281109381603924318296,914749458669699214114196137807873013061721,914749459643373729428114477731924622383198,7493741914255329007830958923515170754182453344,7493709241166497477164406695743588637710948451,2139382853850607218198875576422,32210130306090624194549959415240809,10036353585819168826599769356230956242944137322,25962752060549764262578406019602539,696981374021653717518250292483452143016045,30830530399284500387288126004828278,4107749086650341497,4107678717906163835,31436548886215157979274,1393958760278249887178221021078019966638220,3783299521305122723869572929678,696982703574217560394166525173456816281756,502895776268746819076542077066179230188908804988672164,33748837860482896358188916876279030563435303153070324069636268,502896873064084296795560364007159652676395892986550456,2228552017807249618943146268857,2535592584787088897419703752891,921953237446683983492639817489986156980167635290495164,232140323704228159727868093,272037974948632716422617278,20771653705709708188312407660304575,3169280050826692272139925952704,10142205125085246017967721440155841,10385851615280202633383372511418562,10304702149267915897954249730955459,10304702158946406058651975116921028,10142413171556249846133802480867525,84777354533148439812884501967968317884230700112071,20771653702081896955120888212363464,2466261898843615275038140537034,51428197180698687822738935266562600612634396434382036210063646,1393962083348219529120825458379667855907105,110348280337824833009084591246181799307020939499812,5709671415985387303434368606771769558005455144,217632033277260507711707433,3723878398533872721526152501547,2535573241235889101223127456045,290170533932934933614172473,81756933848534357692519516704634181949,268409131580566560356211007,166168672528053819742415013560416147776,1677063049808832362910771954400180547754307,20203617475326897377956381836187977,1393924196131113138187435205060510138767693,2416730996874286876269943757134,309522645683363088960821584,2525627403647438611418224433489,2297888753102746234881818401106,3819448341754452308,231605383187432437619879082120621514246998001486299024144015724201740617390423,304677643984518454491650393,307104349844871049873987931,8475197962124370251947439175031292228221016415,766339489697067755734470988054662205520564721795996065,1350403942564537838235371818387785034733986,276877220794718876200475043,297423793991242609478179236,276871612317904150830619050,169491742517507646206013409467498240429,2387034944959824495108957673902,3451292826476653665510056330692616306403754881919079104244585069812159,10973240797101630572086985925557503430237100482,28272990834496746827858382922624932766169891771165561141836139128690055679]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 461107819773836074853198659920791351145110056346377626216705905771412322205095063902518499627384076701128224790992140172391490438851973522183972888252849608217451316870447988014529546513798414737197962702253021353461099537500182282524176687553957200577173443580207803497592411482655004618764114822418737165681478639574527094770339114348446514476640454281454511859489249073067172463337920452355613503537655617533619515343719769127323596485451627933196123438514493164696721509863785492632920405402045247990533257429084653810010791758109179670766906271221235656323298720309281586282884536485933257849549391005735604955963221531693219609864739089203904365524856810392438935957565041716372707810945438928672613562877963044714306604924701662928275058421929854082051620952490227918058856743634632270128299112012212347646635789970748159639365409856403843970738449727642479102262474490024747934865929441961653971007953404026430266044126441378991229483384812067239189723195364223652966419535603915346372146041921293972635514950580966838686066381673409141426783599842422222996909774876932802424206036774900570157737866761465678865496074619421229624562810719667802860112943766214479882377186138366766707624956452880476213232917460626318723802473609038105815660030589454969842254341065336916966495290132020625216789471651640906590533392897646717179703506368231289681674271274652704527804320381735170129333734049544092136235178526853662020518327166154691857303616856435902279026775111485721762471834176470223180056351186513014793562663774013840476646667129918782911672052671192523679235933947327487347539108366836200303338581120887742730777105220395690296109888608957178412580594884101911012295927559325155764983087740725477923023403072081838522447160968421150220521143748490146548348234419899965319181051095495705179476680553057403345654777367758941576367384620525100940524660692203126989794000796374051314070521382402166920791018007913604997887569821102087254037873827491095084822795237020611396231256668792302668413280736323104714702252181599952563051932881948175331662617699809175116302373925947930518134559086780641009707637157047320437670733867106030912814320298843434286253405633166778348608464956619594030558578611245012101749027912331687600484353081896922402112111692004084464177133526350885949803844060844234889868759284645516328480394074369256735532708220786245182612995254153355430609625582224064057506407143574235146784036551990181212762007317980594985630086024231805580416753218232418926304000916490629550349688763156507014789878446465406853168153702143246164579909995734666736691960800756398683380385136754870201347504709242219447210983180814279204925170103635433422833869133541549874829010914879883245808509017200626979843687812481444897203929705447411942067583511050837714182951824916479043216897494758772291935516755437532632381445158013390214357408613067920077546006149053450100602585148598228563508518240869488708770964301475367162515300001963161064953634760104076833515860527518534152161071339559182771674110270608907571972300637968328088585551908111370084944235372283974242758821155560547824490090127217515838159098198672916006654378164508034567632493493276600002062164740882259683005771855779192942264758726283789907159284422277037311547182464296926128528872128921327378901450272307939997674649685271512126)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [93547479481510059091564448193806395046008064317960,2476177509301538271429877996042,2317687330807708971350300563980,309522645521136743473453581,33832327020621847998572786104048143,11419370043258282506490464979861969106774530587,2535592584787088871020418603548,3723878399419406447471489751581,309522645665370679878851102,37783526022810445781536,30992789678531565876365894257449506,691536856232048340511687632346929394358819,137757279540889691803220888449577798779914090846780,1312278360413147986811328336872159623518785,308310915688428879440484941,33832327020622881016240913838119502,34156647478486546852604745595624015,30830530401702795198710924717496913,25962682755250377431154673724070482,1393966069733667157841965676185443389151829,25962722369331634563323470496045654,304684285785520988619184733,37192960029470448065118,290170534095339431124179551,34535439787401395214944,494475453367069110094142053,479968343531693559997667942,2227012523872900316502944248182297559079528,6277856101159507790861686433906549313083993083147581168235,3931900672130203148748774349420,13630789516704225927292148277975676,493266528736527943417993854,478759418901152393321519743,61387797048615543051446435951649986379897501194881,13630829150130953333196330930281093,13738173804382741205284590113487606550021053063,111665456209411159274407334344532433545,7493731025885743187018365816268010958565415563,111664239264854285348659116995899562636,61388778450205602554492560649246440999398040115855,34535439787402737392273,232139438260286119052843667,914762087877241142937025050585854122269337,46773628239750298542033005067642304356063705537178,13382069657230765027853973417681252508894632603,245252951054120384636087392799660186271,46493614581129476456795878695789092938791525240884808774507060381696694944,3451243450491827053595130647650174957841748736902016653221674599324365,51428197156747962893720247865749116395402343794375977531087570,33102556415704140317095303790729939,93547167183940400092441691319706710529288338414293,2347385801311392010981060582102,3050356800613450082207563684568,2099763938070932324591596903129,25962752021863400093065534578924252,2535592586705766480248910158557,2535602258554919147658795326175,170161387127454904431178875342951815909,297422908529495077502524144,170161387127408960675096873966268324603,2139382857244862179753859848956,24339961177118580614623372737944317,33945864616756353702657,2466261898843615275029819038466,2387027691404276312182170589955,37634672962161467300612,287759176754973586400713477,276876482852898336198138630,421287737822117265058985289434752248115939270574331726614001621769,10973240797101630611707111811769702385456683786,502896507599455649055453876620739255039610147170097933,18733306608603552102379056019385526891674475278,680641837828663489052670360903226650925839,7405521343759166479275872531124049103781579035468706585360,16994082604698738451984910333466970234805001014,309521759861331986184182583,2337507671391592660293560703801,3783299521305122719464814517051,20771653708129330714983746105252670,212686865157380271538707378892490709823,33945864616756353702722,36750364191111018453837,36454369571818324630351,6277841126976966040220080409557643175833248647594783284065,282920816586794547373415270,442483380261466877296319335,2327553368222955485343113288552,28272141502372123732895395766677430938354248228307984427153555810503891817,2446441556193282000034335038319,2416750342639168027690791115632,1419778842063616560039321061350613712851889293321314567297020085804188043240168652273411299114063475941381556701827002551450821467135]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 11140720927181134872728754610637161574308186519719449256310721035610190287068969659475778894448674677324154031630476510369180935711510744305921785632802566169867483327956531997232522947042483303375125842716204871599109255821399809789160339144302462934742117501985737149019078537216869746815000704760400491915049461547235887322279744568035765668048229240867903813165133656129918520869091808537892956007732514241348016576880584534121302154081429571122260256910501961572450268081798217929282613540355478412707459786206118681200416256168611572603565489010441960119522191910732539501048082287203432899970782385142016896255045136832160299301340692957112791769601457848171974111206821738396947596495183342529385583200835712917421208396883103609074490395548007598681237856311174330880784345683605233266628802747944706476872845930466739990791697903074159584216882998351825582626022321076280216879443497117520837759864973536634792526981379073701213845237547275056068448372683654919988772012176231852028236771632442674672027113121279507073029614704962461829995401034560295852010579388988721739981040115485745861795001825285989269761249514912948632870332316517942212831754784311749549482661909994144367628641495075694686157488411240003736335022038846764644482986009866728311117113226793360940213843610443533391075628260044423507737440363534747174716253122466958438045721429652663194409156519179594479844907781068512949906120781179683702943468061638817892022510666388402881184484170291642456471063423757369908822734816109878402888786106283168398252324944961233211142003121581907963732736138058143203210975003307011453271398230674635607649317132782966073479992805001583688773823047212763306881017476248252397491058846171266885016353265793674284604431612410010850781159515162718649989016543501300493674785103223558547629218881920745770336075271007166500395740982284883457469607564360214425394578957760053351589541710576724045287886488937345256512010740383639465070340995472456600312921106731943730627426572516771567119052839682597209177350061546335856943735351227546254427502501015030044725698022316711252553265136891549981245484926851945904344516531550804119687939585002506384833817262011079112528731349737742011949309562544077935739396523984999060843197095935988808446062419967917309876556335715687688911440233656707379831815686573578194348071528358985064114662683917336363576080561147717306182138501462753691922829502545841663018554629060854848365248769749934916040543739910701906006562206599558344904759365313241157292782782822005422062053316750190365470170155723750316931438604716712119314682821192743730485391193916576605947901443360959184121315471753878304360808605779862022799894682134005385001364108165731174620988392066576182947320117122207461961509723494900269293676353858785043091917253000908372321406752792260175820522586001413481866095336918984949054559330549339202322964338859959548557342484035517307744231314100293067657306161765688112767536924792829421912582741104998904652508336573548826541549497095899238234769286134379039333886468633903874505241331797874942848848508392904023962583006399417677223464123288711788830731619763222704733976932618934788388988959273695859925934817912365545045582472963717913742294283599040398978291836920893185247716394279232009039805445012767851037964)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [28272141502372123732895395766677430937024695684245550262662209938364603423,766338028195430424831552784369829489237351551816965231,34536232493505190304881,11419337390112333458704255302172028054749322358,2317690958323325808568800910455,3451189148238784635363207491049491081342071316927552122636907687713914,309522645683363088961084539,7871399994760269260824600548079128756849839707895677033614,686209149240797412875270644137080966637533343567782734710625410199,46493614635431729499214110618410426735911359182138684736317945121399381157,301056917940763953852587178,170161387176995478250344712985709386924,37192095212952838642868,1393962083753946955408824675698272642538677,291386101679666075253611703,32470161148235592408249,309522645683349901532929210,282921849910707452722289854,2317695794026532282062182030527,297423793991242603572075712,301056475146855187855187137,170161873994417072833907209801005538499,142243623358560248810873879190975028420,278086146560290300984827077,284125167235591924536384711,203123447504174285474503882,7871399994760269260824600548079115458222993978625413323979,76534544089016360197299648074087735153081327482189215857646803,76333676833485448137501685701662079710787820131040857995222235,162184477570773288781391454091856846045,7493747368079661487023795038851820488229690615,696981374021653712682104292167166415248633,152214861795708999778240702730497957114,228514579263063413040094511,766338759660068963205847919060997499798649671991434679,766338759660052607719730374836518022423425452980051389,6277862087835634309065156191289428127196332547104488824287,766338759660052621676867739305256020394650585435217385,1897362868478950268591202645123635244303166058206132575061945828562301950885109247]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 61684155660822683381914891818850597083306616997764696080330757760992164742639790361214713003374137506236504776928627307884167352918062122966282852030992582660002523603307441427752878936117024706454631746511550948170315528691492133189526228329492182349148572797741428663263039672163664815894702260471889627845011938402328213626514635684250771678608207684403892779469348532891144383736416082433725859071786371842467062333539748152114399001912632009164604444902399666249278934297003807460155203668157501978982159212523131592537233076118416297060983892387051956202145475335629211271514599031630545432667649671170347298427754472773429945319108449890029238779334141730843138856955538478093966863439784113210245124479592925585109009435197919290970063331646458586326259879809061739185673747450975993674673255437065383591980287412773471841738523411167925519591263352996659277868814163161165210568768250389602297446390773170967370019962627139642865943622725826127213762853624217104129787179748124114489642872350533617218511589273839433044516484693942916458992465597034825945882713465375821774603926820282527463203760405080450042355482256567025735216899856080484565664499786119975777149468500542401517482888815821954358708987274157932012846001800871646007702606377829546402886600910616104009361609526439403175139816016243455292040350975733193582231133643234379217084039773421949023167594447056292999810421694925828006531792584871485095856748040165132170119316755788714351744589383701838843283380154641084922104660260126765286337510657756323085273581789545933388224532371388821898544173619288372299743646147679688687273222919914129121598429842810054066470149038573649373839393436462500631383850685090188907343546689237794784705229692864471753886674711796203027560198558477502829453984017740247883319219032085455989159551824106522936665640264727471277291476184845458436926915900810009100282246416074927741311075472993483377932401586320215369255162713293027657931678371479427516506332526138701798178278041102929857362867478393704387740556526160427018342480038340613927781111957870727981041644232691907990965518437328712236518969038986270996699492790851435299987463372248750069007543505183101519929379947524826308347420615097208707414851301944745728609879006537623219503815631703688087909630556182445478654345043465251212840415869146821025997207904447805755226824199471663624543718155600218270898347781565692444846408070299990361728973698918385054334897493893738609403027668882921671999848788286127347848719782812423301018443079651082725029453523989007316535058319257750620332716376758052943319619494529256132880594236290610475864579411913744807864639151738046546819893942371423775042669021822938185238142699976651339575394361468488304232605847781165062335055942709489313040308094914553710487997325865905812594035613344655581038235148244135092106831533709153403408747268030702325255986037535962245748959915979080204922899160755600900883300061917943865444200582949052306499430105472291860333483838921156911458230180072915380)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3763492480381408793662777597463,282921259470781905940782616,2264846169735365057284750591048585334599315870767456574989536867524131,232139881090491981160160809,308311358410152487914053163,308311358338094893876125228,93547211785430797153687974391143255788606480195119,272039155396120644710309424,11419370043258201357041382819311152263473667633,232138551825778662972857908,2287990063621260711210505215541,170159439808130006262387355836394774071,20771713057915590144031551116287544,9244707590550932367787410599619760123633805715722187578937,1225142812747953738185528240221409256939066,1350403942564537833399225727999505953955389,309522645232906367321218623,25732797665008920454062327072005523474445084889125230000832018406119317068,628659079673799080498073293021325624758970891102920375375108218456,2367219441554580562980744994393,2466248593722326672720104005210,11062421990519836482704572960341127273557270108,93547479525063540924145221023966986815705068085054,93547479470618364326413285087315352296477460537181,93547479394385807430534356642920810912484112474012,574749410639766693868459538379124279320631167077392302,11419370043258201357041382819311152245220057013,766340951198813978988808184634222696988936093513818062,742385840693990145313567302682274959266196385650843603,6277865082086533971390640588253625507100797343512275460066,308309292014620640293986277,51428270728508008842903054661435085881426259509582129263812607]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 347013235532603969750245427699026552439616289090487880344499092969487225317167789776331230871017688561161566262192118464526702606415587166466645126893323858018318085497759059263037232270624927194668843598884813612974442222904947503672011260133720334716744913162302501472007255473978240407442859384051294115673587301888780678487626060541942011233618873895274305548320717772314036560328793274850692029253069009988073760192709688493933481504773976787996509024264566046962317701811114990760638509838774461649124398368966787608992250080522582401490278363479304285051379140056242364496152078094494435541220623876073744127747724861196710217081686585823789063173084642998900134605990543679042085307937398609573985514020342233324109913533169729662199595623280736719571284108796733158094821676647752561797865416548147030806160363875757030012480776874673855011300411066410565325192250508417762233614115427886459887516756593327136181777656213324324213025236459329108685920559360048604265065142863868886685397164340558531932281039898608178844744818443364948880538376671108742384393125624079109572452581709369129306064665023448394135888829843572943078289317749613033272172274360808908285528129822091382759670587605416845230933888387348534436357630796517389452646904111307070795542232977586041718452786966955160934001778447756515159767083273340730603195748129052454123118242281145849624869800273266571213979714880879589487562254785363813664859021453820465410025014788030112965884910452883086527950015539971573546570812026884937366146958927161579766431625310921473062514759620593402543308854931113321345334796955218330665265127372302878842662163784976150869023668453215629483164289523313069488079380631006440828410105406031744141328672506635706445348088964625788501518655641076320931777524851352760203400548504444503945179541057750407433769546858162247315718888239092878958155088121403710107246639903553288721040439285624843918238316964824959573370955590332619792842127559357436460164653117569337981128065174021525566369329391552163767671169073567527539253973129237277143246791968346412181000027659232616853634217256269554262855040197970286230809252811980016414300220493394362778437616976927329746959713238749364347882619987494896507426676350918736159430971087219775695830743628901459175339181307649697519183396444059096057867497985747342134035120447938937341581471939212188919405457881365730528576600247196644531701384703162480640342458970266303068402783819793237881437838465060791899844494262000955349493099567000839852211286421604800897151297751199064416092605623588382376360860077733313397579632800841849176152927578606670345315436154514306872840865188189399085763595362704104673216692505530257792652648138445162899591199077178370789354846031265451838270845281628880599249092183267903853958429956670313573083175158589284631978386520747867807844737223488997361278088215257611688664932623505296742807352800249011544110929408787429938891893919812727588639470403599087335662368)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [766329988464559586879316668810954830167869863519822094,766338393570839757557282335291037371502850235295867325,766329988464559586879316668810961766179687968858710467,6277775265501672135715362150899416922431370135515673403886,6277775265501672135715362150899416922431298064727495942646,6277775265501672135715362150899416922431460207508220813822,228514579263063413040095743]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 653406484276609398890892019022249919435345288307381886662055544656360647453344670659976049346337453781302365528259870571035741479981606787304055565535157428976499632592078961247927440576199601566983115477779243966107095489490442272954241049553917136174366763015746149606662762012145477513174914886152229924728068514887408831935087036908051788748542211350597209076895372111931676518413292727965266774028120987888698079797847878640367567603122935942203498196923809591900075734010642539093351048224175870836985265148044317197916362734687353393187652737591944301807594949036335448330789488274149920586222361369451776485883690905669725168560700842153194990180698392279540191965660780285690793210770769016292183277263884703863652005403268343338244031257687190348228270710201106941195702942549678713864851407982767876111201729811160155522529723489502816191498043256356165301428013047388443421443032372193362534334488137892128652069304316415849364019101415962275507888991629936633795547135709784916808481687056106208853797937883463517647172006909945412692962178144862864146972571175540484900828163765571724566663486195041802763362756927618301127812948223454192336134717312159351020796785243280009512537584770516088423840672818591662685369738769079710905801069315469477753884373168924502023277572358017394308374277564949836184310386791862814755585394388152876492147943234854579656843627404750991007147967455429281800632685938678442492589982007141308466873067280923300435705617846377043448737437269228508216483844404603708711468010200503393248073647733898590814442695126814706305625294031050428641741159547472062730813862060873864733991304608922433276141851890381511591260975935012201722791012277025015597833025678054524612049169731492277769812794888063019045025931745997316791343156532377885691078466802371106196030121946566509588739829474007558883866284694551266989535091867524982341027800906402941755447550738017348689477968067191436831569585946057756103406539131565317643386495126217221330958093963539952353459599592671995882803027896616386750495927786930489072795676258144662904418827756120665568983647471959703546736770313163547732856046350377730001050642940407467864944923255316343116600663427522077337644829656045108141097456901408398460907362142104505400139260499030430767449470675446438704502214683402224974245173961506578822604179553403074853850988371936485961514839810510524449091411206096953481475449154474496851846962086551052646639734733436086570399638476681175116355446771832164428352892941638724076035272979541455863863169307629485391456056768460291003013524539579114841278531689861979166557209383368031981073270572262806361989633375926149284320816759812062407604350173113538611684764120106619949825997593936050504535204174468024968979827277609311752302709965484284362421711768803931352942042295420986847397054)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1393946128636452316421703778925715375006270]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 63 s9 8704 (Replay.Compact.unpack 63 8704 5113859251612616343090299989777834262030701671587863042065321438110886014941886218055290957990996854140244198571269386085209474248340610405161108513436031320496395416094326852204584134202115216807976611921981122831191672930676283827023156865886130000783173035012277542786276707264479756123783513733910867535348836486141375075461964250387475054)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012447.Roots f) : Sat f 115792089291236088765142423818216821632738754234634697431084015811418965147648 := by
  have h := step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))) 8766
  rw [show get s10 8766 = 115792089291236088765142423818216821632738754234634697431084015811418965147648 by decide +kernel] at h
  exact h
end Packed012447
open Q7.Orbit012447
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have bit3 : assign z 94 = true := by
    have eq : assign z 94 = true ↔ Seen z 29 1 := cell (x:=29) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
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
  have bit7 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 84 = false := by
    have eq : assign z 84 = true ↔ Seen z 19 1 := cell (x:=19) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 112 = true := by
    have eq : assign z 112 = true ↔ Seen z 47 1 := cell (x:=47) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (115792089291236088765142423818216821632738754234634697431084015811418965147648 : Nat).testBit i → i=40 ∨ i=45 ∨ i=157 ∨ i=168 ∨ i=183 ∨ i=187 ∨ i=189 ∨ i=192 ∨ i=225 ∨ i=256 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (115792089291236088765142423818216821632738754234634697431084015811418965147648 : Nat) < 2^k := lt_of_lt_of_le (show (115792089291236088765142423818216821632738754234634697431084015811418965147648 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (115792089291236088765142423818216821632738754234634697431084015811418965147648 : Nat).testBit i.val → i.val=40 ∨ i.val=45 ∨ i.val=157 ∨ i.val=168 ∨ i.val=183 ∨ i.val=187 ∨ i.val=189 ∨ i.val=192 ∨ i.val=225 ∨ i.val=256 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
